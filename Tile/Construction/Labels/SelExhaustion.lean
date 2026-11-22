/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.CertNative
public import Tile.Construction.Family.TipFibreCensus
public import Tile.Construction.Family.AlphabetPresenter
public import Tile.Construction.Select.SkipRows
public import Tile.Construction.Passes.Delay.OriginBoundary
public import Tile.Construction.Labels.LabelOwnershipR1Seed
public import Tile.Construction.Labels.LabelOwnershipR1DRP
public import Tile.Construction.Labels.LabelOwnershipRace55
public import Tile.Construction.Labels.LabelOwnershipR1FrameZero
public import Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
public import Tile.Construction.Labels.LabelOwnershipR1F
public import Tile.Construction.FrameZero.ApexSeamBFFree
public import Tile.Construction.Prefix.EvenSourceLabels
import all Init.Data.Repr

@[expose] public section

/-!
# The `c43-r1-BF` namespace census outside SELECT

Every installed inventory family other than the CBP (SELECT) families `.cbp side` is
checked against the literal stem `c43-r1-BF` (`BFNs`).  The result `bf_census` says: every
face label of such a family that begins with `c43-r1-BF` is a **foreign BF port**
(`ForeignBF`), an explicit closed set:

  `"c43-r1-BF" ++ d ++ T ++ Tile.Construction.Frames.Frozen.suffix k`, with `d, k : Fin 4` and `T`
  one of the six literal north17 base tails of `bfTails`:
  `lo[e,e:kH.sel,3]`, `lo[o,o:kH.sel,3]`, `lo[e,e:kH.out,3]`, `lo[o,o:kH.out,3]`,
  `ln[e,e:kH.out,0]`, `ln[o,o:kH.out,0]` (each wrapped `:north[north17[base,…]]]`).

So the only keys a non-SELECT family ever publishes in the BF namespace are `H.sel`
(the BGATE launch, parity `e`, and the ORIGIN_E gate launch, parity `o`) and `H.out` (the
FAN `bfLaunch`/`bfReaderStart` handoffs).  The digit `d` and frame `k` are left free.

`ForeignBF` is direction-aware: an `H.sel` label sits on the installed `+z` face `zp`
(BGATE, BGATE_SIDE, ORIGIN_E gate; the frame rotations fix `+z`).  The FAN `H.out`
handoffs carry **no** direction clause (their faces are not tracked here: that would need
a walk of the FAN station/route generators).

## Which families carry BF labels

* `.bgate j`, `.bgateSide side outer`: the frame-selected `bfLaunch` (`H.sel`, `e`).
* `.originGate j`: the inverse-frame gate head (`H.sel`, `o`;
  `Tile.Construction.Passes.Delay.OriginBoundary.gate_face_classification`).
* `.fan side`: the two source labels `.bfLaunch p` (`lo[p,p:kH.out,3]`) and
  `.bfReaderStart p` (`ln[p,p:kH.out,0]`) after the side rename `BF0 ↦ BFside`; the rename
  is computed exactly (`Tile.Construction.Select.SkipRows.replace_one_of_noByte`).
* every other family: **no** `c43-r1-BF` label at all (`¬ BFNs ℓ`, the stronger form).
  In particular `.cdprime` is entirely `c43-r1-RET:`, DRP's retired head is `c43-r1-B0:`
  (separated at character 9), and the `.f` (TRV/DELAY/LFT/TDM/TDN), `.z10b`, `.drp`,
  `.seed` alphabets are walked structurally on **every** face, `+z` included.

## The one argument

`Sep p`: the literal `p` and `c43-r1-BF` are prefix-incomparable (a `decide` on two short
literals).  `Stem ℓ`: `ℓ` is such a literal followed by anything; it is closed under
right-append, so a left-associated spelling is a `Stem` as soon as its head literal is.
A `Stem` label is never in the BF namespace (`Stem.not_BFNs`).  The `.f` and `.z10b` walks
are the structural walks of `Tile.Construction.Seed.ForeignLabelCensusHard.lean` (sections `FLCTrv`,
`FLCLft`, `FLCTdm`, `FLCTdn`) and of `Tile.Construction.Family.AlphabetPresenter.lean` (`Z10BT`),
re-run here with this `Sep` (their stems are opaque witnesses, so they cannot be reused for a
different excluded stem; the walk text is unchanged except for tactic macro names).

## Carried hypotheses (generated codebooks only)

* `Q6ECodebookBF` (`.q6e`): every entry of the generated Q6E codebook
  `Tile.Construction.Prefix.EvenLabelData.labelAt` is a `Stem` or the lookup default `""` (same
  status as `Q6ECodebookStem`; an off-line grep finds no `c43-r1-B` literal in that file).
* `RetCodebookBF` (`.ret`, `.retSide`): every entry of `Tile.Construction.Return.RoleData.labelName`
  and its `stripDriver`-ed form is `Sep` (289 entries are `c43-r1-RET:…`, one `c43-r1-PRB:…`;
  an off-line grep finds no `BF` in that file).

No `sorry`, `axiom` or `native_decide`; every `decide` reads short literals or `Fin 4`.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

/-! ## The BF namespace, separating stems, and the foreign BF ports -/

/-- `ℓ` lies in the BF namespace: it begins with the literal `c43-r1-BF`. -/
def BFNs (ℓ : String) : Prop := ("c43-r1-BF" : String).toList <+: ℓ.toList

/-- The six literal north17 base tails the non-SELECT families publish after
`c43-r1-BF<d>`. -/
def bfTails : List String :=
  [":north[north17[base,lo[e,e:kH.sel,3]]]", ":north[north17[base,lo[o,o:kH.sel,3]]]",
   ":north[north17[base,lo[e,e:kH.out,3]]]", ":north[north17[base,lo[o,o:kH.out,3]]]",
   ":north[north17[base,ln[e,e:kH.out,0]]]", ":north[north17[base,ln[o,o:kH.out,0]]]"]

/-- The two `H.sel` tails (the BGATE and ORIGIN_E gate launches). -/
def selTails : List String :=
  [":north[north17[base,lo[e,e:kH.sel,3]]]", ":north[north17[base,lo[o,o:kH.sel,3]]]"]

/-- The four `H.out` tails (the FAN handoffs `bfLaunch`/`bfReaderStart`). -/
def outTails : List String :=
  [":north[north17[base,lo[e,e:kH.out,3]]]", ":north[north17[base,lo[o,o:kH.out,3]]]",
   ":north[north17[base,ln[e,e:kH.out,0]]]", ":north[north17[base,ln[o,o:kH.out,0]]]"]

/-- **A foreign BF port on face `dir`**: `c43-r1-BF<d>` followed by one of the six north17
base tails (`lo`/`ln`, parity `e`/`o`, key `H.sel` or `H.out`, level `3`/`0` as listed in
`bfTails`), followed by a frame suffix; and if the key is `H.sel` (`selTails`), the face is
the installed `+z` face `zp`.  (The `H.out` FAN handoffs carry no direction clause.) -/
def ForeignBF (dir : Direction 3) (ℓ : String) : Prop :=
  ∃ (d k : Fin 4), ∃ T ∈ bfTails,
    ℓ = "c43-r1-BF" ++ toString d.val ++ T ++ Tile.Construction.Frames.Frozen.suffix k ∧
    (T ∈ selTails → dir = Tile.Checker.TreeStock.zp)

theorem outTails_spec : ∀ T ∈ outTails, T ∈ bfTails ∧ T ∉ selTails := by decide

/-- A literal stem `p` separates from the BF namespace: `p` and `c43-r1-BF` are
prefix-incomparable. -/
def Sep (p : String) : Prop :=
  ¬ p.toList <+: ("c43-r1-BF" : String).toList ∧ ¬ ("c43-r1-BF" : String).toList <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep; infer_instance

/-- `ℓ` begins with a separating literal stem. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A stemmed label is not in the BF namespace.** -/
theorem Stem.not_BFNs {ℓ : String} (h : Stem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  have hp : p.toList <+: (p ++ rest).toList := by
    rw [String.toList_append]; exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp hb with h' | h'
  · exact h1 h'
  · exact h2 h'

theorem str_toString (s : String) : toString s = s := rfl

/-- Peel a left-associated spelling down to a head literal that separates. -/
macro "bf_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by decide) | apply Stem.append))

/-- `ℓ` literally begins with `P`. -/
def Pre (P ℓ : String) : Prop := ∃ rest, ℓ = P ++ rest

theorem Pre.lit {P ℓ : String} (h : P.toList <+: ℓ.toList) : Pre P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem Pre.append {P ℓ : String} (h : Pre P ℓ) (x : String) : Pre P (ℓ ++ x) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ x, String.append_assoc ..⟩

macro "bf_pre_tac" : tactic =>
  `(tactic| repeat (first | apply Pre.append | exact Pre.lit (by decide)))

/-- The census predicate of one family. -/
abbrev BFCensus (F : Tile.Construction.Family.Family String) : Prop :=
  F.FaceLabelsIn (fun d ℓ => BFNs ℓ → ForeignBF d ℓ)

/-- The stronger census: no BF-namespace label at all. -/
abbrev NoBF (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ ℓ => ¬ BFNs ℓ)

theorem NoBF.census {F : Tile.Construction.Family.Family String} (h : NoBF F) : BFCensus F :=
  fun i e l hl hb => absurd hb (h i e l hl)

/-- Face labels of a family that are all stemmed. -/
abbrev FaceB (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ ℓ => Stem ℓ)

theorem FaceB.noBF {F : Tile.Construction.Family.Family String} (h : FaceB F) : NoBF F :=
  fun i e l hl => (h i e l hl).not_BFNs

theorem faceB_union {F G : Tile.Construction.Family.Family String} (hF : FaceB F) (hG : FaceB G) :
    FaceB (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceB_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Stem l) :
    FaceB F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-- Appending a frame suffix keeps a stem. -/
theorem Stem.label {s : String} (h : Stem s) (j : Fin 4) :
    Stem (Tile.Construction.Frames.Frozen.label j s) :=
  h.append _


/-! # The `.f` walk (copied from `Tile.Construction.Seed.ForeignLabelCensusHard.lean`, separation
now against `c43-r1-BF`) -/

/-! ### Component `TRV` (separating stems on every face) -/
/-!
# Separating stems of the TRAVEL (TRV) and DELAY component labels

Every face label of the frame-zero TRAVEL family `trvFamily` and every
(tagged) face label of the DELAY family `delayFamily` begins with a
separating literal stem (`Stem`): a literal that does not start with `S`
and is prefix-incomparable with `c43-r1-DRP:`.

The proof is a structural walk over the source generators.  Every TRV
label is one of
* a north17 station port `northPortSpell g` (head `c43-r1-north[north17[`),
* a guide port `guidePortSpell` (heads `c43-r1-guide-in[`, `c43-r1-edge[`,
  `c43-r1-guide-fork[`),
* a reset start (`c43-r1-reset-start[`),
* a keyed route label `routeLabel k family fields` with a literal family
  (`c43-r1-edge`, `c43-r1-reset-…`),
* a receiver launch `nextLaunch p k` (a TRV, DELAY, TDM or TDN north17 `lo`
  port, all with head `c43-r1-north[north17[base,`).
Every DELAY label constructor is spelled with one of the analogous heads,
the unused excursion fallback `UNUSED-EXCURSION-LABEL`, or the gate base
`c43-r1-north[north17[base,lo[e,e:kTRV.H`.
-/

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-! ## Tiles and placed lists all of whose labels have a stem -/

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-! ## TRAVEL label spellings -/

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g <;> (dsimp only [northPortSpell, northBase]; try simp only
                                                              [←
                  String.append_assoc]) <;> bf_stem_tac

/-- Every TRAVEL guide port begins with a literal guide/edge head. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only [← String.append_assoc]) <;> bf_stem_tac

theorem trv_resetStartSpell_stem (p : Parity) (s : Tile.Construction.Travel.TrvControl.State) :
    Stem (resetStartSpell p s) := by
  (dsimp only [resetStartSpell]; try simp only [← String.append_assoc]); bf_stem_tac

theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (resetStart p k) := by
  (dsimp only [resetStart]; try simp only [← String.append_assoc]); bf_stem_tac

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
theorem trv_routeLabel_stem (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) (h : Sep ("c43-r1-" ++ family)) :
    Stem (routeLabel k family fields) := by
  simp only [routeLabel, keyed, ← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    Stem (tailEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_tailFork_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (tailFork p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool) :
    Stem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    Stem (lowerEdge p k b i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westIn_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (westIn p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    Stem (westEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westArrive_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (westArrive p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_upperStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (upperStart p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    Stem (headEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
theorem trv_nextLaunch_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (nextLaunch p k) := by
  cases k <;>
    (dsimp only [nextLaunch, trvLaunch, delayLaunch, tdmLaunch, tdnLaunch, northPortSpell,
        northBase, Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
        Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
        Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.Core.modeSpell]; try simp only
                                                            [← String.append_assoc]) <;> bf_stem_tac

end TRV

/-! ## TRAVEL station tiles -/

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl
open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore
  Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide
      Tile.Construction.Travel.TrvStation

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : Stem g₁) (h₂ : Stem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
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

theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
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

theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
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

theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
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

theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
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

theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : Stem a) (hb : Stem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

theorem trv_threeTile_stem (a b c : String) (ha : Stem a) (hb : Stem b) (hc : Stem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5) :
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
theorem trv_stem :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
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
theorem delay_taggedSpell_stem (a : Tile.Construction.Passes.Delay.Core.Label) :
    Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
          Tile.Construction.Passes.Delay.NorthSpelling.northBase]; try
          simp only [← String.append_assoc]) <;> bf_stem_tac
  | guide μ p next port =>
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]; try
          simp only [← String.append_assoc]) <;> bf_stem_tac
  | excursion μ p k port =>
    (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell]; try simp only [])
    exact Stem.lit (by decide)
  | resetStart μ p token =>
    (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]; try
        simp only [← String.append_assoc])
    bf_stem_tac
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.portSpell]; try
          simp only [← String.append_assoc]) <;> bf_stem_tac
  | route μ p k port =>
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]; try
          simp only [← String.append_assoc]) <;> bf_stem_tac
  | gate μ p =>
    (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Family.F0DelayTagged.gateBase,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]; try
        simp only [← String.append_assoc])
    bf_stem_tac

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a


end FLCTrv


/-! ### Component `LFT` (separating stems on every face) -/
/-!
# Separating stems of every LFT face label

Every face label of the R5 LFT String family (`lftFamily`: the sheared LIFT_1
station and keyed-route families, and the LFT.2/3 copy passes) begins with a
separating literal stem (`Stem`).

Proof architecture.
* `Good p` strengthens `Sep p` by asking that neither LFT1 renaming pattern
  (`LFT1.END.LFT1D`, `LFT1D`) can start inside `p`; `LStem` is the matching
  stem predicate.  Every LIFT_1 source label (north17 ports, guide ports,
  reset start, keyed route labels, receiver launch, shear bridge labels) is an
  `LStem`, by its literal head.
* `TileIn P t` says every present face of `t` satisfies `P`; `AllIn P xs`
  lifts it to placed-tile lists.  The source constructors (`tile2`,
  `serialTile`, `setFace`, the station edits, the shear) preserve `AllIn P`
  whenever their new labels satisfy `P`.
* The copy spelling `copySpell` (two `String.replace`s, then a mode suffix)
  sends an `LStem` label to a `Stem` label: `replace_keep` keeps the good
  literal stem.
-/


namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Reader
open Tile.Construction.Passes.Lift.Lft1Store
open Tile.Construction.Passes.Lift.Lft1Return
open Tile.Construction.Passes.Lift.Lft1Guide
open Tile.Construction.Passes.Lift.Lft1Station
open Tile.Construction.Passes.Lift.Lft1Route
open Tile.Construction.Passes.Lift.Lft1Shear

/-! ## Rename-stable stems -/

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  Sep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

/-- `ℓ` begins with a rename-stable separating literal stem. -/
def LStem (ℓ : String) : Prop := ∃ p rest, LftGood p ∧ ℓ = p ++ rest

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem LStem.stem {ℓ : String} (h : LStem ℓ) : Stem ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest, hp.1, rfl⟩

macro "bf_lstem_tac" : tactic =>
  `(tactic| repeat (first | exact LStem.lit (by decide) | apply LStem.append))

/-- **Copy spelling keeps the stem.** The two LFT1 renamings cannot touch a
good stem, and the mode suffix only appends. -/
theorem copySpell_stem (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {ℓ : String} (h : LStem ℓ) : Stem (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        ℓ) := by
  obtain ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ := h
  obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) h1
  obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j)
      (by decide) h2
  refine ⟨p, t2 ++ "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu, hs, ?_⟩
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell,
    Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell, ht1, ht2, String.append_assoc]

/-! ## LIFT_1 source labels -/

theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g <;>
    (dsimp only [northPortSpell, northBase]; try simp only [← String.append_assoc]) <;>
    bf_lstem_tac

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> bf_lstem_tac

theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  (dsimp only [resetStartSpell]; try simp only []); bf_lstem_tac

theorem resetStart_lstem (p : Parity) (k : RouteKey) : LStem (resetStart p k) := by
  (dsimp only [resetStart]; try simp only []); bf_lstem_tac

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (tailEdge p k i) := by
  simp only [tailEdge, routeLabel, keyed]; bf_lstem_tac

theorem tailFork_lstem (p : Parity) (k : RouteKey) : LStem (tailFork p k) := by
  simp only [tailFork, routeLabel, keyed]; bf_lstem_tac

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    LStem (lowerStart p k first) := by
  simp only [lowerStart, routeLabel, keyed]; bf_lstem_tac

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    LStem (lowerEdge p k first i) := by
  simp only [lowerEdge, routeLabel, keyed]; bf_lstem_tac

theorem westIn_lstem (p : Parity) (k : RouteKey) : LStem (westIn p k) := by
  simp only [westIn, routeLabel, keyed]; bf_lstem_tac

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (westEdge p k i) := by
  simp only [westEdge, routeLabel, keyed]; bf_lstem_tac

theorem westArrive_lstem (p : Parity) (k : RouteKey) : LStem (westArrive p k) := by
  simp only [westArrive, routeLabel, keyed]; bf_lstem_tac

theorem upperStart_lstem (p : Parity) (k : RouteKey) : LStem (upperStart p k) := by
  simp only [upperStart, routeLabel, keyed]; bf_lstem_tac

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (headEdge p k i) := by
  simp only [headEdge, routeLabel, keyed]; bf_lstem_tac

theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    LStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  (dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]; try simp only []); bf_lstem_tac

theorem shearLabel_lstem (g : String) (k : Nat) : LStem (shearLabel g k) := by
  (dsimp only [shearLabel]; try simp only []); bf_lstem_tac

/-! ## Face predicates on tiles and placed lists -/

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic
variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3) (g : Option String)
    (ht : TileIn P t) (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

/-! ### The +7 shear -/

variable (hsh : ∀ g k, P (shearLabel g k))
include hsh

theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool) (ha : TileIn P a.2) :
    TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool) (hb : TileIn P b.2) :
    TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
    rw [allIn_cons] at hxs
    have hnext : TileIn P (shifted cur).2 := hxs.1
    simp only [shearGo]
    split
    · rw [allIn_append, allIn_cons]
      exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
        ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
    · split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · rw [allIn_cons]
        exact ⟨hprev, ih _ _ hnext hxs.2⟩

/-- The source shear adds only its private bridge labels. -/
theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
    rw [allIn_cons] at hxs
    exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

/-! ## LIFT_1 stations -/

/-- Close a `TileIn LStem` goal for a two-face tile of north17 ports. -/
macro "bf_north2_tac" : tactic =>
  `(tactic| exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn LStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | bf_north2_tac
      | (intro i _; bf_north2_tac)

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn LStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; bf_north2_tac,
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; bf_north2_tac, allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by bf_north2_tac)

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn LStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn LStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-! ## LIFT_1 keyed routes -/

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn LStem (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_lstem p k
    · exact tailEdge_lstem p k
    · intro d g hdg; cases hdg; exact tailFork_lstem p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_lstem p k
    · exact lowerStart_lstem p k true
    · exact upperStart_lstem p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_lstem p k _
      · exact lowerEdge_lstem p k _
      · intro d g hdg; cases hdg; exact westIn_lstem p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : LStem (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_lstem p k
        · exact westEdge_lstem p k _
      have hout : LStem (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_lstem p k _
        · exact westArrive_lstem p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_lstem p k
      · exact lowerStart_lstem p k false
      · exact upperStart_lstem p k
  · apply allIn_serialPiece
    · exact upperStart_lstem p k
    · exact headEdge_lstem p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_lstem p k

/-! ## LFT.2/3 copy passes -/

theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact copySpell_stem j mu (ht e a ha)

theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) (hxs : AllIn LStem xs) :
    AllIn Stem (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu
                                        t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ hmem
  exact tileIn_copyTile j mu t (hxs _ hmem)

theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move) (launch : String)
    (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
    rw [allIn_cons] at hxs
    cases rest with
    | nil =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
    | cons b tail =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

theorem copy_nextLaunch_stem (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        Stem (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · (dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell]; try simp only []); bf_stem_tac
  · (dsimp only [Tile.Construction.Travel.TrvRoute.trvLaunch,
      Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase]; try simp only [← String.append_assoc])
    bf_stem_tac

theorem allIn_copyOrderedPass (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu b) :=
      allIn_copyMap j mu _ (allIn_stationPiece p _ b)
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _ (allIn_routePieceN p .D _))
      (copy_nextLaunch_stem p j mu)

/-! ## The headline -/

/-- **LFT stems.** Every present face of every generator tile of the R5 LFT
String family — the sheared LIFT_1 stations and keyed routes, and the
sheared LFT.2/3 copy passes — carries a label that begins with a separating
literal stem.  LIFT_1 labels have rename-stable literal heads
(`c43-r1-north[`, `c43-r1-guide…`, `c43-r1-edge[`, `c43-r1-reset-…`,
`c43-r1-shear[`); the copy renaming keeps those heads (`replace_keep`), the
mode suffix only appends, the receiver launch is a north17 port, and the
shear adds only `c43-r1-shear[` bridge labels. -/
theorem lft_stem :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) | ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.union, Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).stem) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h


end FLCLft


/-! ### Component `TDM` (separating stems on every face) -/
/-!
# Separating stems on every face of the TDM component

Every nonblank face label of every physical tile of
`Tile.Construction.Passes.Tdm.PassFamily.componentFamily` (stations with their north17 and
outer-shear bridges, the 63-tile guide, the decision fork, and the sheared
keyed return route) begins with a separating literal stem in the sense of
`Stem`.  The proof is structural: each label constructor of the TDM source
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

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

theorem baseLab_stem (μ : Mode) (family : String) (fields : List String) :
    Stem (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.North.baseLab
  apply modeSpell_stem
  bf_stem_tac

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) : Stem (Tile.Construction.Passes.Tdm.North.localLab j μ p family
        fields) :=
  baseLab_stem _ _ _

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String) :
    Stem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := localLab_stem _ _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdm.North.sa j μ p b) := localLab_stem _ _ _ _ _

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : Stem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  bf_stem_tac

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> bf_stem_tac

theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  bf_stem_tac

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  bf_stem_tac

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]; try simp only [])
    bf_stem_tac

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : Stem g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, Stem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n)) (hg : Stem g) :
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
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-- Discharge a label-stem goal produced by the station grammar. -/
macro "bf_lab_tac" : tactic =>
  `(tactic| with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _
    | exact transitionLab_stem _ _ _ _ _ _
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)

/-- Discharge a tile-stem goal built from `tile2`/`tile3`/`withFace`/`if`. -/
macro "bf_tile_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | bf_lab_tac))

/-- Peel a list of placed tiles. -/
macro "bf_moves_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; bf_tile_tac)))

/-! ## Station -/

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> bf_moves_tac

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> bf_moves_tac
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · bf_moves_tac
    · dsimp only; bf_tile_tac
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> bf_moves_tac

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · bf_lab_tac
  · split <;> bf_lab_tac

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> bf_moves_tac

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  bf_tile_tac

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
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
      | (apply hp; bf_tile_tac))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  bf_tile_tac

theorem station_stem (t : PhysicalTile 3 String)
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

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
    apply modeSpell_stem
    bf_stem_tac

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label of a literal family. -/
macro "bf_route_lab" : tactic =>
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
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend]
       apply modeSpell_stem
       bf_stem_tac))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; bf_route_lab | bf_route_lab
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> bf_route_lab
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; bf_route_lab | bf_route_lab
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; bf_route_lab | bf_route_lab
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> bf_route_lab
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> bf_route_lab
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; bf_route_lab | bf_route_lab

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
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

theorem route_stem (t : PhysicalTile 3 String)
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
theorem tdm_stem :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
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
separating literal stem in the sense of `Sep`.

All TDN spellings are source formulas whose head is one of the literals
`c43-r1-north[north17[base,` (the `northBase` wrapping of every station
label, including `lo` launches and the pass-12 `Q6SER` launch),
`c43-r1-north[north17[bridge,` (cut bridges), `c43-r1-shear[tdn,` (outer
shear chains), `c43-r1-guide-in[`, `c43-r1-edge[guide,`, `c43-r1-guide-fork[`,
`c43-r1-reset-start[`, and `c43-r1-<family>` for the keyed route families
`edge`, `reset-tail-fork`, `reset-lower`, `reset-west-in`, `reset-arrive`,
`reset-upper`.  None begins with `S` and none is comparable with
`c43-r1-DRP:`.

The proof is structural: a tile predicate `TS` ("every present face is
`Stem`") is closed under the tile constructors (`tile2`, `tile3`, `withFace`,
`serialTile`, `if`), and each source generator is walked by its definition.
-/


namespace FLCTdn

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-! ## Tile-level closure -/

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Stem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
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
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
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

theorem northBase_stem (raw : String) : Stem (northBase raw) := by
  unfold northBase; bf_stem_tac

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  unfold Tile.Construction.Passes.Tdn.Core.lo; exact northBase_stem _

theorem q6serLaunch_stem (p : Parity) : Stem (q6serLaunch p) := by
  unfold q6serLaunch; exact northBase_stem _

theorem nextLaunch_stem (j : Pass) (p : Parity) : Stem (nextLaunch j p) := by
  unfold nextLaunch; split
  · exact lo_stem _ _ _
  · exact q6serLaunch_stem _

theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  unfold shearSpelling; bf_stem_tac

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  unfold guideIn; bf_stem_tac

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  unfold guideEdge; bf_stem_tac

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  unfold guideFork; bf_stem_tac

theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  unfold resetStart; bf_stem_tac

theorem baseLab_stem (family : String) (fields : List String) :
    Stem (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.baseLab; exact northBase_stem _

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String) :
    Stem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.localLab; exact baseLab_stem _ _

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) :
    Stem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.transitionLab; exact baseLab_stem _ _

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  unfold Tile.Construction.Passes.Tdn.Station.sa; exact localLab_stem _ _ _ _

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab; bf_stem_tac

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Sep ("c43-r1-" ++ family)) :
    Stem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

/-- Close every `Stem`/`TS`/`OS` goal built from the TDN constructors. -/
macro "bf_ts_tac" : tactic =>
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
      | exact localLab_stem _ _ _ _
      | exact transitionLab_stem _ _ _ _ _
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
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> bf_ts_tac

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
      (try dsimp only) <;> bf_ts_tac
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> bf_ts_tac
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    bf_ts_tac
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> bf_ts_tac
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> bf_ts_tac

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
  · exact transitionLab_stem _ _ _ _ _
  · split
    · exact transitionLab_stem _ _ _ _ _
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> bf_ts_tac
  · subst hm; (try dsimp only); bf_ts_tac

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
  bf_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; bf_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; bf_ts_tac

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
      | (apply patchLo3_TS; bf_ts_tac)

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  bf_ts_tac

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
  split <;> split <;> simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> bf_ts_tac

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
      cases g <;> simp only [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> bf_ts_tac

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  bf_ts_tac

/-! ## Keyed return route -/

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> bf_ts_tac
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> bf_ts_tac
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> bf_ts_tac
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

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
          | exact shear_stem _ _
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
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> bf_ts_tac

/-! ## Assembly -/

theorem stock_TS_of_gen {F : Tile.Construction.Family.Family String} (h : ∀ i, TS (F.gen i)) :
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

end TdnStem

/-- **TDN stems.** Every face label of every tile of the R5 F0 TDN component
(stations with their bridges and outer shear, guide, fork, keyed return route)
begins with a separating literal stem.  Proof: each generator index produces a
stock tile, and every stock tile satisfies `TdnStem.TS` by the structural walk
above. -/
theorem tdn_stem :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TS _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h


end FLCTdn

/-! # The `.z10b` walk (copied from `Tile.Construction.Family.AlphabetPresenter.lean`, separation
now against `c43-r1-BF`) -/

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-! ### Seed block -/

theorem leg_t (l : Tile.Construction.Labels.LegSource.Label) :
    Stem (Tile.Construction.Labels.LegSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> simp only
                                                  [Tile.Construction.Labels.LegSource.spell] <;>
    bf_stem_tac

theorem root_t : Stem Tile.Construction.FrameZero.Seed.privateRootGlue := by
  (dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]; try simp only [])
  bf_stem_tac

theorem seed_t : FaceB Tile.Construction.FrameZero.Seed.family := by
  apply faceB_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Stem l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_t m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_t .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_t)

/-! ### DROP block -/

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_t (g : String) : Stem (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · bf_stem_tac
  · bf_stem_tac

theorem bridge_t (g : String) (k : Nat) : Stem (bridgeLabel g k) := by
  simp only [bridgeLabel]
  bf_stem_tac

theorem oldLaunch_t : Stem (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  exact Stem.lit (by decide)

/-- `portLabel` itself separates from `tdnLaunch` (parity `o` against `e`). -/
theorem portLabel_t : Stem Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.portLabel]
  exact Stem.lit (by decide)

theorem private_prefix_t (g : String) : Stem ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  bf_stem_tac

theorem old_t : FaceB Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceB_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_t g))
    (fun g k hg => hn (hg ▸ bridge_t g k))
    (fun hg => hn (hg ▸ oldLaunch_t))] at hm
  exact Finset.notMem_empty _ hm

theorem private_t : FaceB Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceB_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_t))
    (fun g hg => hn (hg ▸ private_prefix_t g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_t : FaceB Tile.Construction.FrameZero.Drop.family :=
  faceB_union old_t private_t

end Drop

/-! ### Core -/

theorem q6_sourceName_pre (s : Tile.Construction.Prefix.State.State) :
    Pre "Q6SER." (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;> simp only [Tile.Construction.Prefix.State.sourceName] <;> bf_pre_tac

theorem probe_sourceName_pre (s : Tile.Construction.Prefix.ProbeState.State) :
    Pre "PROBE6." (Tile.Construction.Prefix.ProbeState.sourceName s) := by
  cases s <;> (dsimp only [Tile.Construction.Prefix.ProbeState.sourceName]; try
                  simp only []) <;> bf_pre_tac

/-- Q6 north ports: separated at the port tag, the parity, or the `kQ6SER.` key. -/
theorem q6_north_t (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    Stem (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨r, hr⟩ := q6_sourceName_pre s
    cases p <;>
      (dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
          Tile.Construction.Prefix.Spelling.northBase, Tile.Construction.Prefix.Spelling.stateSpell,
          Tile.Construction.Prefix.Spelling.paritySpell]; try
          simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc]) <;>
      bf_stem_tac
  | _ =>
    (dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]; try simp only [← String.append_assoc])
    bf_stem_tac

theorem probe_north_t (g : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    Stem (Tile.Construction.Prefix.ProbeReader.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨r, hr⟩ := probe_sourceName_pre s
    cases p <;>
      (dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
          Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell]; try
          simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc]) <;>
      bf_stem_tac
  | _ =>
    (dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase]; try simp only [← String.append_assoc])
    bf_stem_tac

theorem q6_label_t (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Stem (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_t port
  | downDown l =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    bf_stem_tac
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.guidePortSpell]; try
                    simp only []) <;> bf_stem_tac
  | _ =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    bf_stem_tac

theorem probe_label_t (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Stem (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_t port
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.guidePortSpell]; try
                    simp only []) <;> bf_stem_tac
  | _ =>
    (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]; try simp only [])
    bf_stem_tac

theorem reset_namespace_t (l : String) :
    Stem (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  bf_stem_tac

theorem reset_first_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Stem (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
                  Tile.Construction.Prefix.WorkingReset.resetEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> bf_stem_tac

theorem reset_final_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Stem (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
                  Tile.Construction.Prefix.WorkingReset.returnEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> bf_stem_tac

theorem reset_edge_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Stem (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  bf_stem_tac

theorem reset_role_t (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Stem l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_final_t _
      | with_reducible exact reset_edge_t _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_namespace_t _

theorem return_port_t (a : Tile.Construction.Prefix.Return.Port) :
    Stem (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab]; try simp only []) <;> bf_stem_tac

theorem probe_reset_port_t (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Stem (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_t (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; try simp only []); bf_stem_tac

theorem seal_port_t (a : Tile.Construction.Prefix.SealLN.Port) :
    Stem (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_t (.north (.lo false .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.SealLN.spell,
          Tile.Construction.Prefix.SealLN.oddNamespace,
          Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; try simp only []); bf_stem_tac

theorem core_t : FaceB Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_t m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_t r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_t m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_t m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        Stem m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_t a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_t m

end Z10BT

/-! ## `.f`: assembly over the five components and the TDN.12 runtime image

`Tile.Construction.Labels.LabelOwnershipR1F.installed_sound` reduces every installed F face to a
face of one of the five frame-zero component generators (TRV, DELAY, LFT, TDM, TDN), re-tagged by
the outer frame and rendered (`render` appends `@Fk` or nothing), or, on odd frames, to a face
of the TDN.12/e runtime envelope, whose every tile is a TDN component tile.  Every face,
`+z` included, is stemmed; so `.f` has no BF-namespace label. -/

section F

open Tile.Construction.Family.F0TaggedCore

theorem render_stem {g : FGlue} (h : Stem g.1) : Stem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

theorem stem_of_stock {F : Tile.Construction.Family.Family String}
    (hF : F.FaceLabelsIn (fun _ ℓ => Stem ℓ))
    {t : PhysicalTile 3 String} (ht : t ∈ F.stock) {e : Direction 3} {l : String}
    (h : t e = some l) : Stem l := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact hF i e l h

/-- **`.f`: every face of every installed F frame family is stemmed.** -/
theorem f_faceB (j : Fin 4) : FaceB (r5Inventory.family (.f j)) := by
  intro i e l hl
  rcases Tile.Construction.Labels.LabelOwnershipR1F.installed_sound j i e l hl with
      ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_stem
    change Stem g.1
    rcases hsrc with ((((⟨k, s, hs, rfl⟩ | ⟨k, a, ha, rfl⟩) | ⟨k, s, hs, rfl⟩) |
        ⟨k, s, hs, rfl⟩) | ⟨k, s, hs, rfl⟩)
    · exact FLCTrv.trv_stem k _ s hs
    · exact FLCTrv.delay_stem k _ a ha
    · exact FLCLft.lft_stem k _ s hs
    · exact FLCTdm.tdm_stem k _ s hs
    · exact FLCTdn.tdn_stem k _ s hs
  · simp only [Tile.Construction.Family.F0.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact render_stem (g := (a, j))
      (stem_of_stock FLCTdn.tdn_stem
          (Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r) ha)

end F

/-! ## `.z10b` -/

/-- **`.z10b`: every face of every installed Z10B frame family is stemmed.** -/
theorem z10b_faceB (j : Fin 4) : FaceB (r5Inventory.family (.z10b j)) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e l
      h
  have ht : Stem a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Z10BT.seed_t k _ a hk
    · exact Z10BT.drop_t k _ a hk
    · exact Z10BT.core_t k _ a hk
  exact ht.label j

/-! ## SEED (every face, `+z` launches included) -/

section Seed

theorem seed_launch_stem : Stem Tile.Construction.Family.Seed.launch := by
  unfold Tile.Construction.Family.Seed.launch; exact Stem.lit (by decide)

theorem tdnLaunch_stem : Stem Tile.Construction.Family.SeedFrozenRoots.tdnLaunch := by
  unfold Tile.Construction.Family.SeedFrozenRoots.tdnLaunch; exact Stem.lit (by decide)

theorem normalize_stem {s : String} (h : Stem s) :
    Stem (Tile.Construction.Family.Seed.normalize s) := by
  unfold Tile.Construction.Family.Seed.normalize
  split_ifs
  · exact seed_launch_stem
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact h

theorem bond_stem (k : Nat) (a : String) (h : Tile.Construction.Family.Seed.bond k = some a) :
    Stem a := by
  simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at h
  subst h
  bf_stem_tac

theorem rawLaunch_stem (t : Fin 5) : Stem (Tile.Construction.Family.Seed.rawLaunch t) := by
  unfold Tile.Construction.Family.Seed.rawLaunch
  exact seed_launch_stem.append _

theorem tile_stem (f : Fin 6 → GluePort String) (hf : ∀ k a, f k = some a → Stem a)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.Seed.tile f d = some a) :
        Stem a := by
  obtain ⟨k, hk, -⟩ := Tile.Construction.Seed.RootedNative.tile_face f d a h
  exact hf k a hk

theorem rootAtLaunch_stem (p : Fin 5) (m : Fin 16) (launch : String) (hl : Stem launch)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m
        launch d = some a) :
    Stem a := by
  unfold Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch at h
  refine tile_stem _ ?_ _ _ h
  intro k b hb
  try dsimp only at hb
  split_ifs at hb
  all_goals first | exact bond_stem _ _ hb | (cases hb; exact hl) | cases hb

/-- **SEED: no BF-namespace label on any face.** -/
theorem seed_faceB : FaceB (r5Inventory.family .seed) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e l h with
    ⟨p, m, h⟩ | ⟨p, m, t, h⟩ | ⟨m, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.node at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.root at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | (cases hb; exact rawLaunch_stem _) | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.centre at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ tdnLaunch_stem _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
  · unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h

end Seed

/-! ## DRP (every face, `+z` launches included)

The DRP source walk of `Tile.Construction.Seed.RootedNative` (`station_drp`, `route_drp`, `raw_drp`)
is redone with `Stem` in place of "`+z` or `c43-r1-DRP:`": the `+z` launches are `contLaunch`
(a `c43-r1-DRP:` label), the retired `oldLaunch` (`c43-r1-B0:…`, separated from
`c43-r1-BF` at character 9) and the repaired head's `portLabel` (`c43-r1-north[…`). -/

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- Every present face carries a stemmed label. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ d a, t d = some a → Stem a

theorem drp_stem (a : String) : Stem (Tile.Construction.Labels.DRPString.drp a) :=
  ⟨"c43-r1-DRP:", a, by decide, rfl⟩

theorem drpLabel_stem {a : String} (h : Tile.Construction.Seed.RootedNative.drpLabel a) :
    Stem a := by
  obtain ⟨out, rfl⟩ := h
  exact ⟨"c43-r1-DRP:", out, by decide, rfl⟩

theorem oldLaunch_stem (p : Bool) : Stem (Tile.Construction.Labels.DRPString.oldLaunch p) := by
  cases p <;> simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true,
                  ↓reduceIte] <;>
    exact Stem.lit (by decide)

theorem portLabel_stem : Stem Tile.Construction.Labels.DRPString.portLabel := by
  unfold Tile.Construction.Labels.DRPString.portLabel; exact Stem.lit (by decide)

theorem launch_stem (p cont : Bool) :
    Stem (if cont then Tile.Construction.Labels.DRPString.contLaunch p else
                        Tile.Construction.Labels.DRPString.oldLaunch p) := by
  cases cont
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact oldLaunch_stem p
  · simp only [↓reduceIte]; exact drp_stem _

theorem native_TS (t : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) :
    TS (GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel t) := by
  intro d a ha
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact drpLabel_stem (Tile.Construction.Seed.RootedNative.nativeLabel_drp g)

theorem station_TS (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.stationTiles p b) : TS t := by
  simp only [Tile.Construction.Labels.DRPString.stationTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with (ht | ht) | rfl
  · simp only [Tile.Construction.Labels.DRPSourceNative.nativeTiles,
      Tile.Construction.Labels.DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_TS u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_TS u
  · intro d a ha
    unfold Tile.Construction.Labels.DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> exact drp_stem _

theorem serial_TS (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfinal : Stem finalFace.2) (i : Fin points.length) :
    TS (Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace
        i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [Tile.Construction.Labels.DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact hin
    | exact hedge _
    | exact hfinal

theorem serial_list_TS (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfinal : Stem finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.serialTiles points producer incoming edge
        finalFace) : TS t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_TS points producer incoming edge finalFace hin hedge hfinal i

theorem fork_TS (t : PhysicalTile 3 String)
    (ht : ∀ d a, t d = some a → ∃ s, a = Tile.Construction.Labels.DRPString.drp s) : TS t := by
  intro d a ha
  obtain ⟨s, rfl⟩ := ht d a ha
  exact drp_stem s

theorem route_TS (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.routeTiles p cont n) : TS t := by
  simp only [Tile.Construction.Labels.DRPString.routeTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with ((ht | rfl) | ht) | ht
  · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (drp_stem _) t ht
  · apply fork_TS
    intro d a ha
    unfold Tile.Construction.Labels.DRPString.tailFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (drp_stem _) t ht
    · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (drp_stem _) t ht
    · apply fork_TS
      intro d a ha
      unfold Tile.Construction.Labels.DRPString.middleFork at ha
      split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · exact serial_list_TS _ _ _ _ _ (drp_stem _) (fun _ => drp_stem _) (launch_stem p cont) t ht

theorem raw_TS (i : Tile.Construction.Labels.DRPString.SourceRole) :
    TS (Tile.Construction.Labels.DRPString.rawGen i) := by
  rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
  · exact station_TS _ _ _ (List.getElem_mem k.isLt)
  · exact route_TS _ _ _ _ (List.mem_of_mem_dropLast (List.getElem_mem k.isLt))
  · intro d a ha
    simp only [Tile.Construction.Labels.DRPString.rawGen,
        Tile.Construction.Labels.DRPString.routeHead, Tile.Construction.Labels.DRPString.headTile]
        at ha
    split_ifs at ha <;> cases ha
    all_goals first
      | exact drp_stem _
      | exact launch_stem p cont
      | exact oldLaunch_stem _

theorem repaired_TS : TS Tile.Construction.Labels.DRPString.repairedHead := by
  intro d a ha
  simp only [Tile.Construction.Labels.DRPString.repairedHead,
      Tile.Construction.Labels.DRPString.headTile] at ha
  split_ifs at ha <;> cases ha
  all_goals first
    | exact drp_stem _
    | exact portLabel_stem

/-- **DRP: every face of every installed DRP frame family is stemmed.** -/
theorem drp_faceB (j : Fin 4) : FaceB (r5Inventory.family (.drp j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1DRP.installed_sound j i e l h
  subst hl
  apply Stem.label
  rcases hs with ⟨r, _, hr⟩ | hr
  · exact raw_TS r _ s hr
  · exact repaired_TS _ s hr

end DRP

/-! ## Small literal families -/

/-- A BF-namespace label begins with `c`. -/
theorem BFNs.take1 {l : String} (hb : BFNs l) : l.toList.take 1 = ['c'] := by
  obtain ⟨t, ht⟩ := hb
  rw [← ht, List.take_append_of_le_length (by decide)]
  decide

theorem bfIndex_lt (j : Fin 4) : Tile.Construction.Frames.FrozenBgate.bfIndex j < 4 := by
  unfold Tile.Construction.Frames.FrozenBgate.bfIndex; exact Nat.mod_lt _ (by decide)

/-- The BGATE launch on the `+z` face is a foreign BF port (`lo[e,e:kH.sel,3]`). -/
theorem bfLaunch_foreign (j k : Fin 4) (dir : Direction 3)
    (hd : dir = Tile.Checker.TreeStock.zp) :
    ForeignBF dir (Tile.Construction.Frames.Frozen.label k
        (Tile.Construction.Frames.FrozenBgate.bfLaunch j)) := by
  refine ⟨⟨Tile.Construction.Frames.FrozenBgate.bfIndex j, bfIndex_lt j⟩, k,
    ":north[north17[base,lo[e,e:kH.sel,3]]]", by simp [bfTails], ?_, fun _ => hd⟩
  simp only [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.FrozenBgate.bfLaunch]

/-! ### Directions of the gate launches

The BGATE source key and the ORIGIN_E gate tile are six-slot literals (`mk`), whose only
BF-namespace slot is the sixth (`+z`); the frame rotations fix `+z`. -/

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

theorem mk_cases (a b c d e f : GluePort String) (q : Direction 3) (x : String)
    (h : Tile.Construction.Family.FamiliesSmall.mk a b c d e f q = some x) :
    (f = some x ∧ q = zp) ∨ a = some x ∨ b = some x ∨ c = some x ∨ d = some x ∨
      e = some x := by
  unfold Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · refine Or.inl ⟨h, ?_⟩
    rcases q with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem omk_cases (a b c d e f : GluePort String) (q : Direction 3) (x : String)
    (h : Tile.Construction.Family.OriginE.mk a b c d e f q = some x) :
    (f = some x ∧ q = zp) ∨ a = some x ∨ b = some x ∨ c = some x ∨ d = some x ∨
      e = some x := by
  unfold Tile.Construction.Family.OriginE.mk at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · refine Or.inl ⟨h, ?_⟩
    rcases q with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, zp]

/-- The frame rotations fix `+z`. -/
theorem perm_zp (j : Fin 4) {e : Direction 3}
    (hz : (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow j.val)).symm e = zp) : e = zp := by
  have h0 : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm zp = zp := by
    fin_cases j <;> rfl
  exact (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm.injective (hz.trans h0.symm)

/-- On the RET literal slot no BF label sits. -/
theorem ret_not_BFNs (j : Fin 4) : ¬ BFNs (Tile.Construction.Frames.Frozen.label j
    "c43-r1-RET:ret[D,gate]") :=
  ((Stem.lit (by decide)).label j).not_BFNs

/-- A BF-namespace face of a framed BGATE key is its `+z` face. -/
theorem frameKey_dir (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) (hb : BFNs l) : e = zp := by
  unfold Tile.Construction.Frames.FrozenBgate.frameKey at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey at ha
  rcases mk_cases _ _ _ _ _ _ _ _ ha with ⟨_, hz⟩ | h1 | h1 | h1 | h1 | h1
  · exact perm_zp j hz
  all_goals first | (cases h1; exact absurd hb (ret_not_BFNs j)) | cases h1

/-- A BF-namespace face of an installed BGATE tile is its `+z` face. -/
theorem bgate_dir (j : Fin 4) (i : (r5Inventory.family (.bgate j)).Index) (e : Direction 3)
    (l : String) (h : (r5Inventory.family (.bgate j)).gen i e = some l) (hb : BFNs l) :
    e = zp := by
  have hmem := Tile.Construction.Family.Family.gen_mem_stock (r5Inventory.family (.bgate j)) i
  generalize (r5Inventory.family (.bgate j)).gen i = t at hmem h
  change t ∈ (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).stock at hmem
  by_cases hj : j.val = 0
  · rw [if_pos hj] at hmem
    simp only [Tile.Construction.Family.FamiliesSmall.bgateFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    subst hmem
    unfold Tile.Construction.Family.FamiliesSmall.bgateKey at h
    rcases mk_cases _ _ _ _ _ _ _ _ h with ⟨_, hz⟩ | h1 | h1 | h1 | h1 | h1
    · exact hz
    all_goals first | (cases h1; exact absurd hb ((Stem.lit (by decide)).not_BFNs)) | cases h1
  · rw [if_neg hj, Tile.Construction.Frames.FrozenBgate.stock_family] at hmem
    rw [Finset.mem_singleton] at hmem
    subst hmem
    exact frameKey_dir j e l h hb

/-- A BF-namespace face of an installed BGATE_SIDE tile is its `+z` face. -/
theorem bgateSide_dir (side outer : Fin 4)
    (i : (r5Inventory.family (.bgateSide side outer)).Index) (e : Direction 3) (l : String)
    (h : (r5Inventory.family (.bgateSide side outer)).gen i e = some l)
    (he : e ≠ Tile.Construction.Frames.FrozenBgateSides.inputDir side outer) (hb : BFNs l) : e =
        zp := by
  have hmem := Tile.Construction.Family.Family.gen_mem_stock
      (r5Inventory.family (.bgateSide side outer)) i
  generalize (r5Inventory.family (.bgateSide side outer)).gen i = t at hmem h
  change t ∈ (Tile.Construction.Frames.FrozenBgateSides.family side outer).stock at hmem
  rw [Tile.Construction.Frames.FrozenBgateSides.stock_family, Finset.mem_singleton] at hmem
  subst hmem
  rw [Tile.Construction.Frames.FrozenBgateSides.key_other side outer e he] at h
  exact frameKey_dir _ e l h hb

/-- A BF-namespace face of the ORIGIN_E gate tile is its `+z` face. -/
theorem originGate_dir (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Family.OriginE.gateTile j e = some l) (hb : BFNs l) : e = zp := by
  fin_cases j <;> simp only [Tile.Construction.Family.OriginE.gateTile] at h <;>
    rcases omk_cases _ _ _ _ _ _ _ _ h with ⟨_, hz⟩ | h1 | h1 | h1 | h1 | h1
  all_goals first
    | exact hz
    | (cases h1; exact absurd hb ((Stem.lit (by decide)).not_BFNs))
    | cases h1

end GateDir

theorem bgate_census (j : Fin 4) : BFCensus (r5Inventory.family (.bgate j)) := by
  intro i e l h hb
  have hdir := bgate_dir j i e l h hb
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i e l h with hl | hl
  · rw [hl] at hb
    exact absurd hb (Stem.not_BFNs (by bf_stem_tac))
  · rw [hl]; exact bfLaunch_foreign j j e hdir

theorem bgateSide_census (side outer : Fin 4) :
    BFCensus (r5Inventory.family (.bgateSide side outer)) := by
  intro i e l h hb
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨he, hl⟩
  · have hsplit : "c43-r1-ret[D,gate]#side" = "c43-r1-r" ++ "et[D,gate]#side" := by decide
    have hl' : l = "c43-r1-r" ++
        ("et[D,gate]#side" ++ toString side.val ++ Tile.Construction.Frames.Frozen.suffix
            outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      rw [hsplit]
      simp only [String.append_assoc]
    rw [hl'] at hb
    exact absurd hb (((Stem.lit (by decide)).append _).not_BFNs)
  · have hdir := bgateSide_dir side outer i e l h he hb
    rcases hl with hl | hl
    · rw [hl] at hb
      exact absurd hb (Stem.not_BFNs (by bf_stem_tac))
    · rw [hl]
      exact bfLaunch_foreign _ _ e hdir

theorem cdprime_faceB (j : Fin 4) : FaceB (r5Inventory.family (.cdprime j)) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some s at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ s
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    rw [hl']
    exact (Stem.lit (by decide)).append _

theorem leg_faceB (j : Fin 4) : FaceB (r5Inventory.family (.leg j)) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .leg j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    show Tile.Construction.Family.FamiliesSmall.legFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
    intro i e l h
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.legFamily_prefix i e l h
    rw [hrest]
    exact (Stem.lit (by decide)).append _
  · rw [if_neg hj]
    intro i e l h
    change Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Family.FamiliesSmall.legFamily.gen i) e = some l at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    cases hs : Tile.Construction.Family.FamiliesSmall.legFamily.gen i
        ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            j.val)).symm e) with
    | none => simp [hs] at h
    | some s =>
      have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
      obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.legFamily_prefix i _ s hs
      have hl' : l = "c43-word-" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
        rw [← hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
      rw [hl']
      exact (Stem.lit (by decide)).append _

theorem q6d_faceB (j : Fin 4) : FaceB (r5Inventory.family (.q6d j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound
      j i e l h
  obtain ⟨p, hp⟩ := hs
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("ln[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 0 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc, Nat.toString_eq_repr, Fin.val_zero]
    rw [hl']
    exact (Stem.lit (by decide)).append _
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("lo[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 3 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc, Nat.toString_eq_repr, Fin.val_zero]
    rw [hl']
    exact (Stem.lit (by decide)).append _

theorem q6eStitch_faceB (j : Fin 4) : FaceB (r5Inventory.family (.q6eStitch j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rcases Tile.Construction.Seed.RootedNative.q6eStitch_source_prefix _ s hs with
      ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact (Stem.lit (by decide)).append _
  · rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact (Stem.lit (by decide)).append _

theorem race55_faceB (j : Fin 4) : FaceB (r5Inventory.family (.race55 j)) := by
  intro i e l h
  obtain ⟨g, _, hl⟩ := Tile.Construction.Labels.LabelOwnershipRace55.installed_sound j i e l h
  have hl0 : l = Tile.Construction.Race.Race55Source.baseSpell g.2 ++
      ("#side" ++ toString g.1.val ++ Tile.Construction.Frames.Frozen.suffix j) := by
    rw [← hl, Tile.Construction.Race.Race55Source.spell, Tile.Construction.Labels.SourceSpell.side,
        Tile.Construction.Labels.SourceSpell.suffix, Tile.Construction.Frames.Frozen.label,
      String.append_assoc]
  rcases Tile.Construction.Seed.RootedNative.race55_base_prefix g.2 with ⟨rest, hrest⟩ | ⟨rest, hrest⟩ |
      ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ <;>
    (rw [hl0, hrest]; bf_stem_tac)

/-- The ORIGIN_E gate head, framed, in the explicit `bfTails` form (`lo[o,o:kH.sel,3]`). -/
theorem originGate_head_eq (j : Fin 4) :
    Tile.Construction.Family.OriginE.frameLabel j
        (Tile.Construction.Passes.Delay.OriginBoundary.gateHead j) =
      "c43-r1-BF" ++ toString (⟨(4 - j.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4).val ++
        ":north[north17[base,lo[o,o:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix j := by
  fin_cases j <;> decide

theorem originGate_census (j : Fin 4) : BFCensus (r5Inventory.family (.originGate j)) := by
  intro i e l h hb
  change (Tile.Construction.Family.OriginE.gate j).gen i e = some l at h
  have hmem : (Tile.Construction.Family.OriginE.gate j).gen i ∈
      (Tile.Construction.Family.OriginE.gate j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.gate j).gen i =
      Tile.Construction.Family.OriginE.gateTile j := by
    simp only [Tile.Construction.Family.OriginE.gate, Tile.Construction.Family.Family.stock_ofList,
        List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  have hdir := originGate_dir j e l h hb
  rcases Tile.Construction.Passes.Delay.OriginBoundary.gate_face_classification j e l h with hw | hl
  · rw [hb.take1] at hw
    exact absurd hw (by decide)
  · refine ⟨⟨(4 - j.val) % 4, Nat.mod_lt _ (by decide)⟩, j,
      ":north[north17[base,lo[o,o:kH.sel,3]]]", by simp [bfTails], ?_, fun _ => hdir⟩
    rw [hl]
    exact originGate_head_eq j

theorem originSeal_faceB (j : Fin 4) : FaceB (r5Inventory.family (.originSeal j)) := by
  change (Tile.Construction.Family.OriginE.sealFamily j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  intro i e l h
  have hmem : (Tile.Construction.Family.OriginE.sealFamily j).gen i ∈
      (Tile.Construction.Family.OriginE.sealFamily j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.sealFamily j).gen i =
      Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 := by
    simp only [Tile.Construction.Family.OriginE.sealFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.seal0, Tile.Construction.Family.OriginE.mk] at hs
  split_ifs at hs <;> simp only [reduceCtorEq, Option.some.injEq] at hs <;> subst hs
  · have hl' : l = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    rw [hl']
    exact (Stem.lit (by decide)).append _
  · have hl' : l = "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    rw [hl']
    exact (Stem.lit (by decide)).append _

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_faceB (j : Fin 4) :
    FaceB (r5Inventory.family (.originProbeRace j)) := by
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hs
  obtain ⟨s0, _, hs0⟩ := hs
  have hl' : l = "WRITER_ORIGIN_E:" ++ (s0 ++ (if j.val =
      0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  rw [hl']
  exact (Stem.lit (by decide)).append _

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_faceB (j : Fin 4) : FaceB (r5Inventory.family (.originRetCd j)) := by
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hs
  obtain ⟨s0, _, hs0⟩ := hs
  have hl' : l = "WRITER_ORIGIN_E:" ++ (s0 ++ (if j.val =
      0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  rw [hl']
  exact (Stem.lit (by decide)).append _

set_option backward.isDefEq.respectTransparency false in
theorem fup_faceB (side : Fin 4) : FaceB (r5Inventory.family (.fup side)) := by
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  rw [hl']
  exact (Stem.lit (by decide)).append _

/-! ## FAN: the two `H.out` handoffs are foreign BF ports, everything else is stemmed

Every source FAN spelling is `c43-r1-FAN0`-prefixed, except the two handoffs
`.bfLaunch p` and `.bfReaderStart p`, which are exactly `c43-r1-` ++ `BF0` ++ a `bfTails`
literal.  The side rename `(·.replace "FAN0" _).replace "BF0" ("BF" ++ side)` is computed
exactly on those: `FAN0` does not occur (its byte `A` is absent), and `BF0` occurs once,
with its byte `B` absent elsewhere (`Tile.Construction.Select.SkipRows.replace_one_of_noByte`). -/

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling
open Tile.Construction.Select.SkipRows (NoByte replace_of_noByte replace_one_of_noByte)

theorem fan_spell_cases (g : Label) :
    Pre "c43-r1-FAN0" (spell g) ∨ ∃ T ∈ outTails, spell g = "c43-r1-" ++ ("BF0" ++ T) := by
  cases g with
  | north g =>
    left; cases g <;> (dsimp only [spell, northPortSpell, northBase]; try
                        simp only []) <;> bf_pre_tac
  | guide p s g => left; cases g <;> (dsimp only [spell, guidePortSpell]; try
                                      simp only []) <;> bf_pre_tac
  | excursion p s b g => left; cases g <;> (dsimp only [spell, excursionPortSpell]; try
                                              simp only []) <;> bf_pre_tac
  | resetStart p k => left; (dsimp only [spell]; try simp only []); bf_pre_tac
  | west p g => left; cases g <;> (dsimp only [spell, westPortSpell]; try
                                      simp only []) <;> bf_pre_tac
  | route p g => left; cases g <;> (dsimp only [spell, routePortSpell]; try
                                      simp only []) <;> bf_pre_tac
  | gateWire p k => left; (dsimp only [spell, gateWireSpell]; try simp only []); bf_pre_tac
  | bfLaunch p =>
    right
    cases p
    · exact ⟨":north[north17[base,lo[e,e:kH.out,3]]]", by simp [outTails], by decide⟩
    · exact ⟨":north[north17[base,lo[o,o:kH.out,3]]]", by simp [outTails], by decide⟩
  | bfReaderStart p =>
    right
    cases p
    · exact ⟨":north[north17[base,ln[e,e:kH.out,0]]]", by simp [outTails], by decide⟩
    · exact ⟨":north[north17[base,ln[o,o:kH.out,0]]]", by simp [outTails], by decide⟩

/-- The exact side rename of a `c43-r1-BF0` literal whose tail has no `B`. -/
theorem fan_side_bf_aux (side : Fin 4) (T : String)
    (h0 : 0 < ("c43-r1-" ++ ("BF0" ++ T)).utf8ByteSize)
    (hA : NoByte 65 ("c43-r1-" ++ ("BF0" ++ T))) (hT0 : 0 < T.utf8ByteSize)
    (hB : NoByte 66 T) :
    Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-" ++ ("BF0" ++ T)) =
      "c43-r1-BF" ++ toString side.val ++ T := by
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  have hmerge : ("c43-r1-" : String) ++ ("BF" ++ toString side.val) =
      "c43-r1-BF" ++ toString side.val := by
    rw [← String.append_assoc, show ("c43-r1-" ++ "BF" : String) = "c43-r1-BF" by decide]
  rw [replace_of_noByte ("c43-r1-" ++ ("BF0" ++ T)) "FAN0" ("FAN" ++ toString side.val)
      (by decide) h0 1 (by decide) 65 (by decide) hA,
    replace_one_of_noByte "c43-r1-" "BF0" T ("BF" ++ toString side.val) (by decide)
      (by decide) hT0 (by decide) 66 (by decide) (by decide) hB, hmerge]

/-- The exact side rename of a BF handoff. -/
theorem fan_side_bf (side : Fin 4) (T : String) (hT : T ∈ bfTails) :
    Tile.Construction.Passes.Fan.String.sideSpell side ("c43-r1-" ++ ("BF0" ++ T)) =
      "c43-r1-BF" ++ toString side.val ++ T := by
  simp only [bfTails, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fan_side_bf_aux side _ (by decide) (by decide) (by decide) (by decide)

/-- A side-renamed `FAN0` label begins with the separating stem `c43-r1-F`. -/
theorem fan_fan0_stem (side : Fin 4) (s : String) (hs : Pre "c43-r1-FAN0" s) :
    Stem (Tile.Construction.Passes.Fan.String.sideSpell side s) := by
  obtain ⟨r, rfl⟩ := hs
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  have h0 : ("c43-r1-FAN0" : String) ++ r = "c43-r1-" ++ ("FAN0" ++ r) := by
    rw [← String.append_assoc]; rfl
  rw [h0]
  obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" r "FAN0" ("FAN" ++ toString side.val)
    (by decide) (by decide)
  rw [h1]
  have h1' : "c43-r1-" ++ ("FAN" ++ toString side.val ++ t1) =
      "c43-r1-F" ++ ("AN" ++ toString side.val ++ t1) := by
    simp only [← String.append_assoc]; rfl
  rw [h1']
  obtain ⟨t2, h2⟩ := replace_keep "c43-r1-F" ("AN" ++ toString side.val ++ t1) "BF0"
    ("BF" ++ toString side.val) (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

theorem fan_census (side : Fin 4) : BFCensus (r5Inventory.family (.fan side)) := by
  intro i e l h hb
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
    ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
      (Tile.Construction.Passes.Fan.String.labelName side) = some s at hs
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hs
  subst hl hg
  unfold Tile.Construction.Passes.Fan.String.labelName at hb ⊢
  rcases fan_spell_cases g with hpre | ⟨T, hT, hTe⟩
  · exact absurd hb (((fan_fan0_stem side _ hpre).label _).not_BFNs)
  · rw [hTe, fan_side_bf side T (outTails_spec T hT).1]
    exact ⟨side, Tile.Construction.Passes.Fan.String.outerFrame side, T, (outTails_spec T hT).1,
        rfl,
      fun hs => absurd hs (outTails_spec T hT).2⟩

end Fan

/-! ## `.q6e`: conditional on the generated codebook -/

/-- **Carried (generated codebook).** Every entry of the generated Q6E codebook
`Tile.Construction.Prefix.EvenLabelData.labelAt` begins with a stem separating from `c43-r1-BF`, or
is the lookup default `""`.  Same status as
`Tile.Construction.Seed.ForeignLabelCensusHard.Q6ECodebookStem`: a statement about a 102,405-leaf
literal tree with no generating function, not decided here.  (An off-line grep of
`Tile/Construction/Prefix/EvenLabelData.lean` finds no `"c43-r1-B` literal.) -/
def Q6ECodebookBF : Prop :=
  ∀ k : Nat, Stem (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

/-- The literal stems of the structural Q6E source separate from `c43-r1-BF`. -/
theorem q6eStems_sep : ∀ p ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
    Sep (String.ofList p) := by decide

set_option linter.unusedVariables false in
/-- **`.q6e` has no BF-namespace face**, every frame: every face label of the structural
`Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` begins with a stem of
`Tile.Construction.Prefix.EvenSourceLabels.stemsC`.  The codebook argument `hcb` of the former
literal family is no longer read. -/
theorem q6e_noBF (hcb : Q6ECodebookBF) (j : Fin 4) : NoBF (r5Inventory.family (.q6e j)) := by
  intro i e l h
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some l at h
  obtain ⟨p, hp, rest, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e l h
  exact ((Stem.lit (q6eStems_sep p hp)).append rest).not_BFNs

/-! ## `.ret`, `.retSide`: conditional on the generated codebook -/

/-- **Carried (generated codebook).** Every entry of the generated RET codebook
`Tile.Construction.Return.RoleData.labelName` (290 literals, regenerated by a script) is a
separating stem, and so is its `stripDriver`-ed form.  Not decided here.  (An off-line grep: 289
entries begin `"c43-r1-RET:`, one `"c43-r1-PRB:`, and the file has no `BF` at all; `stripDriver`
only drops the `RET:` tag, `Tile.Construction.Seed.ForeignLabelCensus.stripDriver_structural`.) -/
def RetCodebookBF : Prop :=
  ∀ k : Fin 290, Sep (Tile.Construction.Return.RoleData.labelName k) ∧
    Sep (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k))

set_option backward.isDefEq.respectTransparency false in
theorem retBase_faceB (hret : RetCodebookBF) : FaceB
    Tile.Construction.Return.SourceDecomposition.base := by
  intro i e l h
  cases i with
  | inl i =>
    change Tile.Construction.Return.SourceDecomposition.native255.gen i e = some l at h
    simp only [Tile.Construction.Return.SourceDecomposition.native255,
        Tile.Construction.Family.Family.map, Function.comp_apply,
      GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨k, _, hk⟩ := h
    rw [← hk]
    exact Stem.lit (hret k).1
  | inr i =>
    change Tile.Construction.Return.SourceDecomposition.repair194.gen i e = some l at h
    obtain ⟨k, hl⟩ := Tile.Construction.Seed.RootedNative.repair194_exists_k i e l h
    rw [hl, show Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" from rfl]
    exact (Stem.lit (hret k).2).append _

set_option backward.isDefEq.respectTransparency false in
theorem ret_faceB (hret : RetCodebookBF) (j : Fin 4) : FaceB (r5Inventory.family (.ret j)) := by
  change (Tile.Construction.Return.Side.retFamily j).FaceLabelsIn (fun _ ℓ => Stem ℓ)
  rw [show Tile.Construction.Return.Side.retFamily j =
      Tile.Construction.Frames.Frozen.family j Tile.Construction.Return.SourceDecomposition.base
    from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  rw [← hl]
  exact (retBase_faceB hret i _ k hk).label j

set_option backward.isDefEq.respectTransparency false in
theorem sideBase_faceB (hret : RetCodebookBF) (s : Fin 4) :
    FaceB (Tile.Construction.Return.Side.sideBase s) := by
  intro i e l h
  simp only [Tile.Construction.Return.Side.sideBase, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    Tile.Construction.Return.Side.sideTile, Option.map_eq_some_iff] at h
  obtain ⟨k0, hk0, hl⟩ := h
  obtain ⟨k, hkeq⟩ := Tile.Construction.Seed.RootedNative.repair194_exists_k i _ k0 hk0
  have hno := Tile.Construction.Seed.RootedNative.stripDriver_no_hash k
  have hsplit : Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" := rfl
  obtain ⟨tail', htail'⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) "#side0" "#side0"
      ("#side" ++ toString s.val) (by decide) hno
  rw [← hl]
  unfold Tile.Construction.Return.Side.sideLabel
  rw [hkeq, hsplit, htail']
  exact (Stem.lit (hret k).2).append _

set_option backward.isDefEq.respectTransparency false in
theorem retSide_faceB (hret : RetCodebookBF) (s : Fin 3) (j : Fin 4) :
    FaceB (r5Inventory.family (.retSide s j)) := by
  change (Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId s)
      j).FaceLabelsIn
    (fun _ ℓ => Stem ℓ)
  rw [show Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId s) j =
      Tile.Construction.Frames.Frozen.family j (Tile.Construction.Return.Side.sideBase
          (Tile.Construction.Return.Side.sideOfId s))
      from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  rw [← hl]
  exact (sideBase_faceB hret (Tile.Construction.Return.Side.sideOfId s) i _ k hk).label j

/-! ## The census -/

/-- **The BF-namespace census outside SELECT.**  For every installed inventory family other
than the CBP (SELECT) families, every face label in the `c43-r1-BF` namespace is a foreign
BF port (`ForeignBF`: key `H.sel` or `H.out`, one of the six `bfTails`).  Conditional only
on the two generated-codebook facts `Q6ECodebookBF` (`.q6e`) and `RetCodebookBF`
(`.ret`, `.retSide`). -/
theorem bf_census (hq6e : Q6ECodebookBF) (hret : RetCodebookBF)
    (f : Tile.Construction.Labels.Inventory.Fam) (hf : ∀ s, f ≠ .cbp s) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family f).FaceLabelsIn
        (fun d ℓ => BFNs ℓ → ForeignBF d ℓ) := by
  cases f with
  | cbp s => exact absurd rfl (hf s)
  | bgate j => exact bgate_census j
  | bgateSide side outer => exact bgateSide_census side outer
  | originGate j => exact originGate_census j
  | fan side => exact fan_census side
  | cdprime j => exact (cdprime_faceB j).noBF.census
  | drp j => exact (drp_faceB j).noBF.census
  | f j => exact (f_faceB j).noBF.census
  | fup side => exact (fup_faceB side).noBF.census
  | leg j => exact (leg_faceB j).noBF.census
  | originProbeRace j => exact (originProbeRace_faceB j).noBF.census
  | originRetCd j => exact (originRetCd_faceB j).noBF.census
  | originSeal j => exact (originSeal_faceB j).noBF.census
  | q6d j => exact (q6d_faceB j).noBF.census
  | q6eStitch j => exact (q6eStitch_faceB j).noBF.census
  | q6e j => exact (q6e_noBF hq6e j).census
  | race55 j => exact (race55_faceB j).noBF.census
  | ret j => exact (ret_faceB hret j).noBF.census
  | retSide side j => exact (retSide_faceB hret side j).noBF.census
  | seed => exact seed_faceB.noBF.census
  | z10b j => exact (z10b_faceB j).noBF.census

/-- **The stronger form.** The only non-SELECT families with any `c43-r1-BF` label are
BGATE, BGATE_SIDE, ORIGIN_E_GATE and FAN; every other family has none. -/
theorem no_bf_outside (hq6e : Q6ECodebookBF) (hret : RetCodebookBF)
    (f : Tile.Construction.Labels.Inventory.Fam) (hf : ∀ s, f ≠ .cbp s) (hb : ∀ j, f ≠ .bgate j)
    (hbs : ∀ s o, f ≠ .bgateSide s o) (hg : ∀ j, f ≠ .originGate j) (hfan : ∀ s, f ≠ .fan s) :
    NoBF (Tile.Construction.Labels.Inventory.r5Inventory.family f) := by
  cases f with
  | cbp s => exact absurd rfl (hf s)
  | bgate j => exact absurd rfl (hb j)
  | bgateSide side outer => exact absurd rfl (hbs side outer)
  | originGate j => exact absurd rfl (hg j)
  | fan side => exact absurd rfl (hfan side)
  | cdprime j => exact (cdprime_faceB j).noBF
  | drp j => exact (drp_faceB j).noBF
  | f j => exact (f_faceB j).noBF
  | fup side => exact (fup_faceB side).noBF
  | leg j => exact (leg_faceB j).noBF
  | originProbeRace j => exact (originProbeRace_faceB j).noBF
  | originRetCd j => exact (originRetCd_faceB j).noBF
  | originSeal j => exact (originSeal_faceB j).noBF
  | q6d j => exact (q6d_faceB j).noBF
  | q6eStitch j => exact (q6eStitch_faceB j).noBF
  | q6e j => exact q6e_noBF hq6e j
  | race55 j => exact (race55_faceB j).noBF
  | ret j => exact (ret_faceB hret j).noBF
  | retSide side j => exact (retSide_faceB hret side j).noBF
  | seed => exact seed_faceB.noBF
  | z10b j => exact (z10b_faceB j).noBF

end Tile.Construction.Labels.BFNamespaceCensus

#print axioms Tile.Construction.Labels.BFNamespaceCensus.bf_census
#print axioms Tile.Construction.Labels.BFNamespaceCensus.no_bf_outside

/-!
# `SelExhaustion` for even parity, reduced to named codebook facts; a pinned SELECT argument

`Tile.Construction.Select.CertNative` reduced the certificate `CertSel` of a pinned SELECT argument
to the receiver-image law `SelExhaustion` on checked faces.  Here, for the **even** table of each
installed CBP index `k` (`tab k`: `BF.selTable`, `BF1e`, `BF2e`, `BF3e`) and the pinned
renderer `renderSelect k false`:

## 1–2. The CBP namespace grammar (proved)

`DigitBF k ℓ`: `ℓ` begins `c43-r1-BF<k>`; `BStem ℓ`: `ℓ` begins with a literal
prefix-incomparable with `c43-r1-BF`.  `spell_class` (station spellings, under
`CBPCodebookNamespaced`) and `route_class` (keyed routes): every CBP spelling of side `k` is
`DigitBF k` or `BStem`; `cbp_face_class`: so is every face label of the installed CBP family
of side `k` (frames append).  `DigitBF.inj`: the side digit is determined by the label.

## 3. The assembly (proved)

`selExhaustion_even`: the exhaustion holds from
* the installed CBP structure (even leaf = renderings of the table's stock, `render_mem`;
  odd leaf; keyed routes; other sides separated by the side digit, `cbp_face_class`),
* the outside census `hcen` (every non-CBP family's `c43-r1-BF` labels lie in a foreign
  port set `FB`, direction-aware; `Tile.Construction.Labels.BFNamespaceCensus`),
* and five named facts on the labels `CL T` of checked faces:
  - `H0`: their spellings are in the side-`k` namespace (`c43-r1-BF<k>`);
  - `H1` (fact 1, injectivity, stock form): a stock face label spelling like a checked one
    is that label;
  - `H2` (fact 2, parity separation): no elbowed odd stock face label spells like one;
  - `H3`: no keyed-route port spells like one;
  - `H4`: no foreign `c43-r1-BF` port sits, with that spelling, on the receiving face.

Off-line evidence (Python over the generated sources, not Lean): the even and odd
template and private codebooks are pairwise literally disjoint; the even codebook has
exactly three duplicate templates (classes `226≡277`, `233≡284`, `234≡285`, the `q`, `d`,
`sa` store wires of the two `b = 1` shapes), and in all four even tables no state has rows
of both `b = 1` shapes, so the duplicated labels never co-occur with the same state value
(this is why `H1` is stated in stock form — the plain injectivity of the codebook is false);
every class on a station shape is below the 288 templates; the only route-shaped template
class on a station shape is `37` (`reset-start[e,KEY]`), which is not a keyed-route port.

## 4. The four even tables (proved)

`srcSys T` (the table's stock, physics one, one-tile seed) with `srcSys_obligations`;
`pinnedCert k` (the certificate from the facts above); `pinnedCert_iff k` (certificate ↔
exhaustion: the `bf_pinnedCert_iff` analogue at every index, i.e. for `BF1e`, `BF2e`,
`BF3e`); `sigSel_eq`.

## 5. A pinned SELECT argument (non-vacuity)

`pinnedArg D d cert hn p hp s acts j hrun : ArgsD D` with `pinnedArg_pinned`: the content is
the macroseed's (`seed_framed`), the payload is the seed payload of record `p`; carried are
the certificate, `code.tiles.length = D.n`, and a selecting schedule for `(p, s)`.

## Odd parity

Not covered: the odd tables of `allTables` are pre-elbow (`Tile.Construction.Select.CertNative`).

No `sorry`, `axiom` or `native_decide`; `decide` only on short literals.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Choice
open Tile.Construction.Select.Select
open Tile.Construction.Select.CertSel
open Tile.Construction.Select.CertNative
open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft
  cbp_native_class replace_keep replace_hit NoStartIn)

/-! ## 1. Stems relative to the CBP namespace `c43-r1-BF` -/

/-- The CBP namespace. -/
def bfStem : String := "c43-r1-BF"

/-- `ℓ` begins with `c43-r1-BF`. -/
def BFNs (ℓ : String) : Prop := bfStem.toList <+: ℓ.toList

/-- A literal prefix-incomparable with `c43-r1-BF`. -/
def BSep (p : String) : Prop := ¬ p.toList <+: bfStem.toList ∧ ¬ bfStem.toList <+: p.toList

instance (p : String) : Decidable (BSep p) := by unfold BSep; infer_instance

/-- `ℓ` begins with a `BSep` literal. -/
def BStem (ℓ : String) : Prop := ∃ p rest, BSep p ∧ ℓ = p ++ rest

theorem BStem.lit {ℓ : String} (h : BSep ℓ) : BStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem BStem.append {ℓ : String} (h : BStem ℓ) (x : String) : BStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem prefix_append_str (p r : String) : p.toList <+: (p ++ r).toList := by
  rw [String.toList_append]; exact List.prefix_append _ _

theorem BStem.not_BFNs {ℓ : String} (h : BStem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  rcases List.prefix_or_prefix_of_prefix hb (prefix_append_str p rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

/-- `ℓ` is in the side-`k` CBP namespace `c43-r1-BF<k>`. -/
def DigitBF (k : Fin 4) (ℓ : String) : Prop := ∃ rest, ℓ = bfStem ++ toString k.val ++ rest

theorem DigitBF.append {k : Fin 4} {ℓ : String} (h : DigitBF k ℓ) (x : String) :
    DigitBF k (ℓ ++ x) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ x, by simp [String.append_assoc]⟩

theorem DigitBF.BFNs {k : Fin 4} {ℓ : String} (h : DigitBF k ℓ) : BFNs ℓ := by
  obtain ⟨rest, rfl⟩ := h
  rw [String.append_assoc]; exact prefix_append_str _ _

theorem DigitBF.inj {k k' : Fin 4} {ℓ : String} (h : DigitBF k ℓ) (h' : DigitBF k' ℓ) :
    k = k' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  have h1 : (bfStem ++ toString k.val).toList <+: ℓ.toList := by
    rw [hr]; exact prefix_append_str _ _
  have h2 : (bfStem ++ toString k'.val).toList <+: ℓ.toList := by
    rw [hr']; exact prefix_append_str _ _
  have hlen : (bfStem ++ toString k.val).toList.length ≤
      (bfStem ++ toString k'.val).toList.length := by
    fin_cases k <;> fin_cases k' <;> decide
  have := List.prefix_of_prefix_length_le h1 h2 hlen
  revert this
  fin_cases k <;> fin_cases k' <;> decide

/-! ## 2. Every CBP face label of side `k` is in the side-`k` namespace or separated -/

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

theorem noStart_BFk_FUP0 (k : Fin 4) : NoStartIn (bfStem ++ toString k.val) "FUP0" := by
  fin_cases k <;> decide

theorem lit_two_replace_b (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : BSep L) :
    BStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem sideSpell_class (k : Fin 4) (x : String) (hx : CBPNative x) :
    DigitBF k (sideSpell k x) ∨ BStem (sideSpell k x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · left
    have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString k.val ++ t1) =
        (bfStem ++ toString k.val) ++ t1 := by
      simp only [bfStem, ← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep (bfStem ++ toString k.val) t1 "FUP0"
      ("FUP" ++ toString k.val) (by decide) (noStart_BFk_FUP0 k)
    rw [h2]
    exact ⟨t2, rfl⟩
  · right
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString k.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString k.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString k.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    right
    exact lit_two_replace_b _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem invalid_class (k : Fin 4) (n : Nat) :
    BStem (sideSpell k ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString k.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString k.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- **Station spellings of side `k`** are in the side-`k` namespace or separated from it
(given the codebook certificate `CBPCodebookNamespaced`). -/
theorem spell_class (hcb : CBPCodebookNamespaced) (k : Fin 4) (l : Bool × Label) :
    DigitBF k (spell k l) ∨ BStem (spell k l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact Or.inr (invalid_class k l.2.1)
  | some x => exact sideSpell_class k x (cbp_native_class hcb l.1 l.2 x h)

/-- **Keyed-route spellings of side `k`** are in the side-`k` namespace or separated. -/
theorem route_class (k : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    DigitBF k (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) ∨
      BStem (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) := by
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key
    case align =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case pace =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case fup =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "FUP"),
        show ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" by decide]
      exact BStem.append (BStem.lit (by decide)) _
    case bterm =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc,
          String.empty_append]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "north[north17[base,lo["),
        show ("c43-r1-" : String) ++ "north[north17[base,lo[" = "c43-r1-north[north17[base,lo["
          by decide]
      exact BStem.append (BStem.lit (by decide)) _
  all_goals
    left
    exact ⟨_, by simp only [Tile.Construction.Family.SelectKeyedRoute.spell, bfStem,
      Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]; rfl⟩

end CBPGrammar

/-- **Every face label of the installed CBP family of side `k`** is in the side-`k`
namespace or separated from `c43-r1-BF` (frames only append). -/
theorem cbp_face_class (hcb : CBPCodebookNamespaced) (k : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).FaceLabelsIn
      (fun _ ℓ => DigitBF k ℓ ∨ BStem ℓ) := by
  intro i e l h
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound k i e l h
  have hcls : DigitBF k s ∨ BStem s := by
    rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
    · exact spell_class hcb k g
    · exact route_class k parity key p
  unfold Tile.Construction.Frames.Frozen.label
  rcases hcls with h1 | h1
  · exact Or.inl (h1.append _)
  · exact Or.inr (h1.append _)

/-! ## 3. The assembly -/

section Assembly

open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Native.SelectClassifier (renderSelect)

/-- The source labels on checked faces of the table's templates. -/
def CL (T : BFSelectTable) (l : Label) : Prop := ∃ t e, Checked T t e ∧ t e = some l

theorem liftTile_comp {A B C : Type} (g : B → C) (h : A → B) (s : PhysicalTile 3 A) :
    GlueLift.liftTile g (GlueLift.liftTile h s) = GlueLift.liftTile (g ∘ h) s := by
  funext d; simp [GlueLift.liftTile, Option.map_map]

/-- The pinned renderer of an even tile is the installed even-leaf image. -/
theorem render_eq (k : Fin 4) (s : PTile) :
    renderSelect k false s = Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (GlueLift.liftTile (spell k) (GlueLift.liftTile (fun l => (false, l)) s)) := by
  rw [liftTile_comp]; rfl

/-- Rendered even tiles of the side-`k` data are installed. -/
theorem render_mem (k : Fin 4) (De Do : Data) (hcbp : Tile.Construction.Passes.Cbp.Elbow.cbp k =
    Tile.Construction.Passes.Cbp.Elbow.cbpFamily De Do)
    (s : PTile) (hs : s ∈ De.stock) :
    renderSelect k false s ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.cbp k)).stock := by
  change _ ∈ (Tile.Construction.Family.Select.physicalFamily k).stock
  rw [Tile.Construction.Family.Select.stock_physicalFamily, render_eq]
  apply Finset.mem_image_of_mem
  rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift, hcbp,
      Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
  exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))

variable (T : BFSelectTable) (k : Fin 4)

-- Keep the installed stock abstract during membership reasoning.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The frame direction map of side `k`. -/
abbrev σk : Direction 3 → Direction 3 :=
  Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)

theorem σk_symm (d : Direction 3) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)).symm (σk k d) = d :=
  Equiv.symm_apply_apply _ d

theorem σk_opp (d : Direction 3) : (σk k d).opposite = σk k d.opposite :=
  (Geometry.QuarterTurn.rotateDirection_opposite _ d).symm

theorem render_face (s : PTile) (d : Direction 3) :
    renderSelect k false s (σk k d) =
      (s d).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) := by
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

/-- **The SELECT exhaustion for the even renderer of side `k`**, from the CBP grammar, the
outside census `hcen` (with its foreign-port set `FB`), and the named codebook facts
`H0`–`H4` on the labels of checked faces. The joint system enters only through `hinc`: the
receivers of a CBP-namespace (`BFNs`) label are the corresponding fibre of the v7g catalog
`r5Inventory`. `selExhaustion_even` (old stock) and `selExhaustion_even_installed` (the
P5-repaired installed stock) supply it. -/
theorem selExhaustion_even_of_fibre (Do : Data)
    (hcbp : Tile.Construction.Passes.Cbp.Elbow.cbp k =
        Tile.Construction.Passes.Cbp.Elbow.cbpFamily T.base.data Do)
    (U : System 3 String)
    (hinc : ∀ (u : PhysicalTile 3 String) (e : Direction 3) (L : String), u e = some L →
      BFNs L → incomingTiles U u e = Tile.Construction.Labels.Inventory.r5Inventory.fibre e.opposite
          (some L))
    (S0 : System 3 Label) (hS0 : S0.tileSet = T.base.data.stock) (hS0g : S0.glue = physics)
    (hcb : CBPCodebookNamespaced)
    (FB : Direction 3 → String → Prop)
    (hcen : ∀ f, (∀ s, f ≠ .cbp s) →
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).FaceLabelsIn
          (fun d ℓ => BFNs ℓ → FB d ℓ))
    (H0 : ∀ l, CL T l → DigitBF k (spell k (false, l)))
    (H1 : ∀ l, CL T l → ∀ s ∈ T.base.data.stock, ∀ d l', s d = some l' →
      spell k (false, l') = spell k (false, l) → l' = l)
    (H2 : ∀ l, CL T l → ∀ s ∈ Do.elbow.stock, ∀ d l', s d = some l' →
      spell k (true, l') ≠ spell k (false, l))
    (H3 : ∀ l, CL T l → ∀ parity key p,
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, l))
    (H4 : ∀ t e l, Checked T t e → t e = some l →
      ¬ FB (σk k e).opposite (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l)))) :
    SelExhaustion T S0 (renderSelect k false) (σk k) U := by
  intro t e hc
  have hsrc : ∀ v, v ∈ incomingTiles S0 t e ↔ v ∈ T.base.data.stock ∧ v e.opposite = t e ∧
      (t e).isSome := by
    intro v
    rw [mem_incomingTiles, hS0]
    constructor
    · rintro ⟨hv, hb⟩
      have hb' : 0 < S0.glue.bond (v e.opposite) (t e) := hb
      obtain ⟨g, h1, h2, -⟩ := (GluePhysics.bond_pos_iff _ _ _).1 hb'
      exact ⟨hv, h1.trans h2.symm, by rw [h2]; rfl⟩
    · rintro ⟨hv, he, hs⟩
      refine ⟨hv, ?_⟩
      show 0 < S0.glue.bond (v e.opposite) (t e)
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hs
      rw [he, hg]
      exact (GluePhysics.bond_pos_iff _ _ _).2 ⟨g, rfl, rfl, by rw [hS0g]; simp [physics]⟩
  cases hte : t e with
  | none =>
    have hft : renderSelect k false t (σk k e) = none := by rw [render_face, hte]; rfl
    ext u
    constructor
    · intro hu
      rw [mem_incomingTiles] at hu
      have hb : 0 < U.glue.bond (u (σk k e).opposite) (renderSelect k false t (σk k e)) := hu.2
      rw [hft] at hb
      obtain ⟨g, -, h2, -⟩ := (GluePhysics.bond_pos_iff _ _ _).1 hb
      cases h2
    · intro hu
      obtain ⟨v, hv, -⟩ := Finset.mem_image.mp hu
      have := ((hsrc v).1 hv).2.2
      rw [hte] at this
      cases this
  | some l =>
    have hcl : CL T l := ⟨t, e, hc, hte⟩
    set L := Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        k) (spell k (false, l)) with hL
    have hft : renderSelect k false t (σk k e) = some L := by rw [render_face, hte]; rfl
    have hLd : DigitBF k L := (H0 l hcl).append _
    rw [hinc _ _ _ hft hLd.BFNs]
    ext u
    rw [Tile.Construction.Family.Inventory.mem_fibre]
    constructor
    · rintro ⟨hus, hul⟩
      obtain ⟨fam, hfam⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hus
      by_cases hf : ∃ k', fam = .cbp k'
      · obtain ⟨k', rfl⟩ := hf
        by_cases hk : k' = k
        · subst hk
          change u ∈ (Tile.Construction.Family.Select.physicalFamily k').stock at hfam
          rw [Tile.Construction.Family.Select.stock_physicalFamily] at hfam
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hfam
          rw [σk_opp, Tile.Construction.Frames.Frozen.tile_apply, σk_symm] at hul
          rw [Tile.Construction.Family.Select.stringFamily,
              Tile.Construction.Family.Family.stock_union, Finset.mem_union] at hv
          rcases hv with hv | hv
          · rw [Tile.Construction.Family.Select.stationStringFamily,
              Tile.Construction.Family.Family.stock_lift, hcbp,
              Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily] at hv
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            rcases Finset.mem_union.mp hw with hw | hw
            · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
              simp only [GlueLift.liftTile, Option.map_map, Option.map_eq_some_iff,
                Function.comp_apply] at hul
              obtain ⟨l', hl', hL'⟩ := hul
              have hsp := Tile.Construction.Frames.Frozen.label_injective _ hL'
              have hll := H1 l hcl s hs _ l' hl' hsp
              subst hll
              refine Finset.mem_image.mpr ⟨s, (hsrc s).2 ⟨hs, by rw [hl', hte], by rw [hte]; rfl⟩,
                  ?_⟩
              rw [render_eq]
            · exfalso
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
              simp only [GlueLift.liftTile, Option.map_map, Option.map_eq_some_iff,
                Function.comp_apply] at hul
              obtain ⟨l', hl', hL'⟩ := hul
              exact H2 l hcl s hs _ l' hl' (Tile.Construction.Frames.Frozen.label_injective _ hL')
          · exfalso
            obtain ⟨idx, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hv
            change (Tile.Construction.Family.SelectKeyedRoute.sourceTile k' idx _).map _ = _ at hul
            obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp hul
            obtain ⟨pt, -, rfl⟩ := Option.map_eq_some_iff.mp ha
            exact H3 l hcl _ _ _ (Tile.Construction.Frames.Frozen.label_injective _ hL')
        · exfalso
          obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hfam
          rcases cbp_face_class hcb k' i _ L hul with h1 | h1
          · exact hk (h1.inj hLd)
          · exact h1.not_BFNs hLd.BFNs
      · exfalso
        push_neg at hf
        obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hfam
        exact H4 t e l hc hte (hcen fam (fun s h => hf s h) i _ L hul hLd.BFNs)
    · intro hu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hs1, hs2, -⟩ := (hsrc s).1 hs
      refine ⟨Tile.Construction.Family.Inventory.mem_stock.mpr
          ⟨.cbp k, render_mem k _ Do hcbp s hs1⟩, ?_⟩
      rw [σk_opp, render_face, hs2, hte]
      rfl

/-- CBP-namespace receivers in the P5-repaired installed stock are the v7g catalog fibre:
neither a deleted key nor an inserted seam key carries a `c43-r1-BF` label on any face
(`Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF`, `seamFork_face_not_BF`), so
`r5InventorySeam_fibre_eq` applies with both side conditions. -/
theorem installed_incoming_eq_oldFibre (U : System 3 String)
    (hU : U.tileSet = Tile.Construction.Platform.TileNumbering.installedInventory.stock)
        (hpos : ∀ g, 0 < U.glue.strength g)
    (u : PhysicalTile 3 String) (e : Direction 3) (L : String) (hu : u e = some L)
    (hL : BFNs L) :
    incomingTiles U u e = Tile.Construction.Labels.Inventory.r5Inventory.fibre e.opposite
        (some L) := by
  have hb : Tile.Construction.FrameZero.ApexSeamRepair.bfChars <+: L.toList := by
    have hs : bfStem.toList = Tile.Construction.FrameZero.ApexSeamRepair.bfChars := by
        unfold bfStem; decide +kernel
    rw [← hs]
    exact hL
  rw [Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.incomingTiles_eq_fibre U hU hpos u
      e L hu]
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j p _ h
    exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j p _ L h hb
  · intro j p _ h
    exact Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF j p _ L h hb

/-- **The SELECT exhaustion, P5-repaired installed stock**
(`Tile.Construction.Platform.TileNumbering.installedInventory`). Same conclusion and same
census/codebook premises as `selExhaustion_even`; only the stock hypothesis differs. -/
theorem selExhaustion_even_installed (Do : Data)
    (hcbp : Tile.Construction.Passes.Cbp.Elbow.cbp k =
        Tile.Construction.Passes.Cbp.Elbow.cbpFamily T.base.data Do)
    (U : System 3 String)
        (hU : U.tileSet = Tile.Construction.Platform.TileNumbering.installedInventory.stock)
    (hpos : ∀ g, 0 < U.glue.strength g)
    (S0 : System 3 Label) (hS0 : S0.tileSet = T.base.data.stock) (hS0g : S0.glue = physics)
    (hcb : CBPCodebookNamespaced)
    (FB : Direction 3 → String → Prop)
    (hcen : ∀ f, (∀ s, f ≠ .cbp s) →
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).FaceLabelsIn
          (fun d ℓ => BFNs ℓ → FB d ℓ))
    (H0 : ∀ l, CL T l → DigitBF k (spell k (false, l)))
    (H1 : ∀ l, CL T l → ∀ s ∈ T.base.data.stock, ∀ d l', s d = some l' →
      spell k (false, l') = spell k (false, l) → l' = l)
    (H2 : ∀ l, CL T l → ∀ s ∈ Do.elbow.stock, ∀ d l', s d = some l' →
      spell k (true, l') ≠ spell k (false, l))
    (H3 : ∀ l, CL T l → ∀ parity key p,
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, l))
    (H4 : ∀ t e l, Checked T t e → t e = some l →
      ¬ FB (σk k e).opposite (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l)))) :
    SelExhaustion T S0 (renderSelect k false) (σk k) U :=
  selExhaustion_even_of_fibre T k Do hcbp U
    (fun u e L hu hL => installed_incoming_eq_oldFibre U hU hpos u e L hu hL)
    S0 hS0 hS0g hcb FB hcen H0 H1 H2 H3 H4

end Assembly

/-! ## 4. The four even tables, the source system and the pinned certificates -/

section Tables

open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Native.SelectClassifier (renderSelect)

/-- The even SELECT table read by installed CBP index `k`. -/
def tab : Fin 4 → BFSelectTable
  | 0 => BF.selTable
  | 1 => BF1e.selTable
  | 2 => BF2e.selTable
  | 3 => BF3e.selTable

/-- The odd (pre-elbow) data of installed CBP index `k`. -/
def oddD : Fin 4 → Data
  | 0 => BF0o.data
  | 1 => BF1o.data
  | 2 => BF2o.data
  | 3 => BF3o.data

theorem cbp_tab (k : Fin 4) : Tile.Construction.Passes.Cbp.Elbow.cbp k =
    Tile.Construction.Passes.Cbp.Elbow.cbpFamily (tab k).base.data (oddD k) := by
  fin_cases k <;> rfl

/-- **The source system of a table**: exactly its stock, physics strength one, a one-tile
seed (the start LU). -/
def srcSys (T : BFSelectTable) : System 3 Label :=
  Tile.Construction.Travel.TdnJ.oneTileSystem physics T.base.data.stock
      (T.base.data.luTile T.selS.val)
    (T.base.wf.luTile_mem _ T.selS.isLt)

theorem srcSys_obligations (T : BFSelectTable) :
    T.base.data.driver.Obligations (srcSys T) (selIndex (srcSys T)) :=
  T.base.data.driver_obligations T.base.wf (srcSys T) rfl (subset_refl _)
    (fun v hv => Or.inl hv)

/-- `pinnedCert` over the P5-repaired installed stock
(`Tile.Construction.Platform.TileNumbering.installedInventory`). -/
theorem pinnedCert_installed (k : Fin 4) (U : System 3 String) (hτ : U.temperature = 1)
    (hU : U.tileSet = Tile.Construction.Platform.TileNumbering.installedInventory.stock)
        (hpos : ∀ g, 0 < U.glue.strength g)
    (hcb : CBPCodebookNamespaced) (FB : Direction 3 → String → Prop)
    (hcen : ∀ f, (∀ s, f ≠ .cbp s) →
      (Tile.Construction.Labels.Inventory.r5Inventory.family f).FaceLabelsIn
          (fun d ℓ => BFNs ℓ → FB d ℓ))
    (H0 : ∀ l, CL (tab k) l → DigitBF k (spell k (false, l)))
    (H1 : ∀ l, CL (tab k) l → ∀ s ∈ (tab k).base.data.stock, ∀ d l', s d = some l' →
      spell k (false, l') = spell k (false, l) → l' = l)
    (H2 : ∀ l, CL (tab k) l → ∀ s ∈ (oddD k).elbow.stock, ∀ d l', s d = some l' →
      spell k (true, l') ≠ spell k (false, l))
    (H3 : ∀ l, CL (tab k) l → ∀ parity key p,
      Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠ spell k (false, l))
    (H4 : ∀ t e l, Checked (tab k) t e → t e = some l →
      ¬ FB (σk k e).opposite (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l)))) :
    CertSel (tab k) (srcSys (tab k)) (renderSelect k false) (σk k) U (X0 (tab k)) :=
  certSel_of_exhaustion _ _ _ _ _ hτ (srcSys_obligations _)
    (selExhaustion_even_installed (tab k) k (oddD k) (cbp_tab k) U hU hpos (srcSys (tab k)) rfl rfl
        hcb FB
      hcen H0 H1 H2 H3 H4)

end Tables

/-! ## 5. A pinned SELECT argument (non-vacuity witness) -/


/-! ## 6. With the census instantiated -/

end Tile.Construction.Labels.SelExhaustion

#print axioms Tile.Construction.Labels.SelExhaustion.cbp_face_class
#print axioms Tile.Construction.Labels.SelExhaustion.selExhaustion_even_installed