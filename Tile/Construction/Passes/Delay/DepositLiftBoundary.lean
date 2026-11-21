/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositFBoundary

@[expose] public section


/-! Source grammar of the actual LFT component. Sequential copy renaming
preserves the DELAY boundary exclusions; its restored TRAVEL launch is
allowed only on the upward face before direction-preserving shear. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositLiftBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Reader
open Tile.Construction.Passes.Lift.Lft1Store
open Tile.Construction.Passes.Lift.Lft1Return
open Tile.Construction.Passes.Lift.Lft1Guide
open Tile.Construction.Passes.Lift.Lft1Station
open Tile.Construction.Passes.Lift.Lft1Route
open Tile.Construction.Passes.Lift.Lft1Shear
open Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Passes.Delay.DepositCatalogSources Tile.Construction.Passes.Delay.DepositFBoundary
open Tile.Construction.Select.StoreSpelling

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.row Tile.Construction.Passes.Lift.Lft1Control.stateName
  Tile.Construction.Passes.Lift.Lft1Control.sourceStateName Tile.Construction.Passes.Lift.Lft1Control.written Tile.Construction.Passes.Lift.Lft1Control.step
  Tile.Construction.Passes.Lift.Lft1Control.finalKey

/-- The source and each installed copy spelling have separating prefixes.
This predicate does not assert that arbitrary renamed strings are safe. -/
def SpellSafe (s : String) : Prop := PrefixHead s ∧
  ∀ (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode),
    PrefixHead (Tile.Construction.Passes.Lift.CopyFamily.copySpell j μ s)

def Stable (s : String) : Prop := ∃ pre rest,
  s = pre ++ rest ∧ PrefixHead pre ∧
    NoStartIn pre "LFT1.END.LFT1D" ∧ NoStartIn pre "LFT1D"

theorem Stable.literal (pre : String) (hp : PrefixHead pre)
    (hlong : NoStartIn pre "LFT1.END.LFT1D") (hshort : NoStartIn pre "LFT1D") :
    Stable pre := ⟨pre,"",by simp,hp,hlong,hshort⟩

theorem Stable.append {s : String} (h : Stable s) (x : String) : Stable (s ++ x) := by
  obtain ⟨pre,rest,rfl,hp,hlong,hshort⟩ := h
  exact ⟨pre,rest ++ x,String.append_assoc ..,hp,hlong,hshort⟩

theorem stable_spellSafe {s : String} (h : Stable s) : SpellSafe s := by
  obtain ⟨pre,rest,rfl,hp,hlong,hshort⟩ := h
  refine ⟨hp.append _,?_⟩
  intro j μ
  obtain ⟨t1,h1⟩ := replace_keep pre rest "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hlong
  obtain ⟨t2,h2⟩ := replace_keep pre t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j)
    (by decide) hshort
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  rw [h1,h2]
  exact ((hp.append t2).append "~").append _

/-- A short key is replaced after a fixed source prefix. The complete
known prefix guards against a partial longer match across its boundary. -/
theorem short_key_spellSafe (A Q tail : String)
    (hp : PrefixHead (A ++ "LFT"))
    (hlong : NoStartIn (A ++ "LFT1D" ++ Q) "LFT1.END.LFT1D")
    (hA : NoStartIn A "LFT1D") (hQ : NoStartIn Q "LFT1D") :
    SpellSafe (A ++ "LFT1D" ++ Q ++ tail) := by
  have hsplit : A ++ "LFT1D" = (A ++ "LFT") ++ "1D" := by
    rw [show "LFT1D" = "LFT" ++ "1D" by decide,String.append_assoc]
  refine ⟨by rw [hsplit]; exact ((hp.append _).append _).append _,?_⟩
  intro j μ
  obtain ⟨t1,h1⟩ := replace_keep (A ++ "LFT1D" ++ Q) tail "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hlong
  obtain ⟨t2,h2⟩ := replace_hit_keep A "LFT1D" Q t1
    (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) hA hQ
  have hout : (A ++ "LFT1D" ++ Q ++ t1).replace "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j) =
      A ++ (Tile.Construction.Passes.Lift.CopyFamily.passKey j ++ (Q ++ t2)) := by
    simpa only [String.append_assoc] using h2
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  rw [h1,hout]
  have hh := ((((hp.append (toString (j.val+2))).append Q).append t2).append "~").append
    (Tile.Construction.Passes.Lift.CopyFamily.modeName μ)
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.passKey,Tile.Construction.Passes.Lift.CopyFamily.passNumber,String.append_assoc] using hh

/-- A final-D state token is the longer first replacement. Its produced
dot immediately separates it from the second replacement pattern. -/
theorem finalD_spellSafe (A Q tail : String)
    (hp : PrefixHead (A ++ "LFT"))
    (hA : NoStartIn A "LFT1.END.LFT1D") (hQ : NoStartIn Q "LFT1.END.LFT1D")
    (hshort : NoStartIn (A ++ "LFT.") "LFT1D") :
    SpellSafe (A ++ "LFT1.END.LFT1D" ++ Q ++ tail) := by
  have hsplit : A ++ "LFT1.END.LFT1D" = (A ++ "LFT") ++ "1.END.LFT1D" := by
    rw [show "LFT1.END.LFT1D" = "LFT" ++ "1.END.LFT1D" by decide,String.append_assoc]
  refine ⟨by rw [hsplit]; exact ((hp.append _).append _).append _,?_⟩
  intro j μ
  obtain ⟨t1,h1⟩ := replace_hit_keep A "LFT1.END.LFT1D" Q tail
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hA hQ
  have hlong : (A ++ "LFT1.END.LFT1D" ++ Q ++ tail).replace "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) =
      (A ++ "LFT.") ++ (toString (j.val+2) ++ Q ++ t1) := by
    simpa only [Tile.Construction.Passes.Lift.CopyFamily.passName,Tile.Construction.Passes.Lift.CopyFamily.passNumber,String.append_assoc] using h1
  obtain ⟨t2,h2⟩ := replace_keep (A ++ "LFT.") (toString (j.val+2) ++ Q ++ t1)
    "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) hshort
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell,
    Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  rw [hlong,h2]
  simpa only [show "LFT." = "LFT" ++ "." by decide,String.append_assoc] using
    ((((hp.append ".").append t2).append "~").append (Tile.Construction.Passes.Lift.CopyFamily.modeName μ))

macro "ddlf_stable_tac" : tactic =>
  `(tactic| (apply stable_spellSafe; (try simp only [← String.append_assoc,String.reduceAppend]); repeat (first | apply Stable.append | exact Stable.literal _ (by q6foreign_prefix_tac) (by decide) (by decide))))

def loPrefix (p : Parity) : String := "c43-r1-north[north17[base,lo[" ++
  paritySpell p ++ "," ++ paritySpell p ++ ":k"

theorem lo_formula (p : Parity) (s : State) (n : Nat) :
    northPortSpell (.lo p s n) = loPrefix p ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s ++
      "," ++ toString n ++ "]]]" := by
  dsimp only [northPortSpell,northBase,Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,loPrefix]
  rw [show "]]]" = "]" ++ "]]" by decide]
  rw [show "c43-r1-north[north17[base,lo[" = "c43-r1-north[north17[base," ++ "lo[" by decide]
  simp only [String.append_assoc]

theorem lo_finalD_safe (p : Parity) (n : Nat) :
    SpellSafe (loPrefix p ++ "LFT1.END.LFT1D" ++ "," ++ toString n ++ "]]]") := by
  have h := finalD_spellSafe (loPrefix p) "," (toString n ++ "]]]")
    (by cases p <;> dsimp only [loPrefix,paritySpell] <;> q6foreign_prefix_tac)
    (by cases p <;> decide) (by decide) (by cases p <;> decide)
  simpa only [String.append_assoc] using h

theorem northPort_safe (port : NorthPort) : SpellSafe (northPortSpell port) := by
  cases port with
  | lo p s n =>
    rw [lo_formula]
    unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
    cases hn : Tile.Construction.Passes.Lift.Lft1Control.stateName s with
    | q i =>
      cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,loPrefix,paritySpell] <;>
        ddlf_stable_tac
    | header =>
      cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,loPrefix,paritySpell] <;>
        ddlf_stable_tac
    | final key =>
      cases key with
      | D => exact lo_finalD_safe p n
      | T =>
        cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey,loPrefix,paritySpell] <;> ddlf_stable_tac
      | dormantBad =>
        cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey,loPrefix,paritySpell] <;> ddlf_stable_tac
  | _ =>
    dsimp only [northPortSpell,northBase]
    ddlf_stable_tac

theorem guidePort_safe (p : Parity) (s : State) (port : GuidePort) :
    SpellSafe (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> ddlf_stable_tac

def resetPrefix (p : Parity) : String := "c43-r1-reset-start[" ++ paritySpell p ++ ","

theorem resetD_safe (p : Parity) : SpellSafe (resetPrefix p ++ "LFT1D" ++ "]") := by
  simpa only [String.append_empty] using short_key_spellSafe (resetPrefix p) "]" ""
    (by cases p <;> dsimp only [resetPrefix,paritySpell] <;> q6foreign_prefix_tac)
    (by cases p <;> decide) (by cases p <;> decide) (by decide)

theorem resetStartSpell_safe (p : Parity) (s : State) : SpellSafe (resetStartSpell p s) := by
  unfold resetStartSpell resetTokenSpell
  cases hf : finalKey s with
  | none => cases p <;> dsimp only [paritySpell] <;> ddlf_stable_tac
  | some key =>
    cases key with
    | D =>
      have h := resetD_safe p
      dsimp only [resetPrefix] at h
      exact h
    | T => cases p <;> dsimp only [paritySpell] <;> ddlf_stable_tac
    | dormantBad => cases p <;> dsimp only [paritySpell] <;> ddlf_stable_tac

theorem resetStart_safe (p : Parity) (key : RouteKey) : SpellSafe (resetStart p key) := by
  cases key with
  | D =>
    dsimp only [resetStart,routeKeyName]
    have h := resetD_safe p
    dsimp only [resetPrefix] at h
    exact h
  | T => cases p <;> dsimp only [resetStart,routeKeyName,paritySpell] <;> ddlf_stable_tac

def tailPrefix (p : Parity) : String := "c43-r1-reset-tail-fork[" ++ paritySpell p ++ "]#"

theorem tailFork_safe (p : Parity) (key : RouteKey) : SpellSafe (tailFork p key) := by
  cases key with
  | D =>
    dsimp only [tailFork,routeLabel,keyed,routeKeyName]
    simp only [String.intercalate_singleton]
    have h := short_key_spellSafe (tailPrefix p) "" ""
      (by cases p <;> dsimp only [tailPrefix,paritySpell] <;> q6foreign_prefix_tac)
      (by cases p <;> decide) (by cases p <;> decide) (by decide)
    dsimp only [tailPrefix] at h
    rw [show "]#" = "]" ++ "#" by decide] at h
    rw [show "c43-r1-reset-tail-fork[" = "c43-r1-" ++ "reset-tail-fork" ++ "[" by decide] at h
    simpa only [String.append_empty,String.append_assoc] using h
  | T =>
    cases p <;> dsimp only [tailFork,routeLabel,keyed,routeKeyName,paritySpell]
    all_goals simp only [String.intercalate_singleton]
    all_goals ddlf_stable_tac

theorem tailEdge_safe (p : Parity) (key : RouteKey) (n : Nat) :
    SpellSafe (tailEdge p key n) := by
  dsimp only [tailEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ddlf_stable_tac

theorem lowerStart_safe (p : Parity) (key : RouteKey) (first : Bool) :
    SpellSafe (lowerStart p key first) := by
  dsimp only [lowerStart,routeLabel,keyed]
  ddlf_stable_tac

theorem lowerEdge_safe (p : Parity) (key : RouteKey) (first : Bool) (n : Nat) :
    SpellSafe (lowerEdge p key first n) := by
  dsimp only [lowerEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ddlf_stable_tac

theorem westIn_safe (p : Parity) (key : RouteKey) : SpellSafe (westIn p key) := by
  dsimp only [westIn,routeLabel,keyed]
  ddlf_stable_tac

theorem westEdge_safe (p : Parity) (key : RouteKey) (n : Nat) : SpellSafe (westEdge p key n) := by
  dsimp only [westEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ddlf_stable_tac

theorem westArrive_safe (p : Parity) (key : RouteKey) : SpellSafe (westArrive p key) := by
  dsimp only [westArrive,routeLabel,keyed]
  ddlf_stable_tac

theorem upperStart_safe (p : Parity) (key : RouteKey) : SpellSafe (upperStart p key) := by
  dsimp only [upperStart,routeLabel,keyed]
  ddlf_stable_tac

theorem headEdge_safe (p : Parity) (key : RouteKey) (n : Nat) : SpellSafe (headEdge p key n) := by
  dsimp only [headEdge,routeLabel,keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  ddlf_stable_tac

theorem route_nextLaunch_safe (p : Parity) (key : RouteKey) :
    SpellSafe (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch,Tile.Construction.Passes.Delay.Control.Parity.flip,paritySpell] <;>
    ddlf_stable_tac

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

end Generic

/-- Close a `TileIn SpellSafe` goal for a two-face tile of north17 ports. -/
macro "ddlf_north2_tac" : tactic =>
  `(tactic| exact tileIn_tile2 _ _ _ _ (northPort_safe _) (northPort_safe _))

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn SpellSafe (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_safe _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | ddlf_north2_tac
      | (intro i _; ddlf_north2_tac)

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn SpellSafe t) :
    TileIn SpellSafe (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_safe _
  · cases h; exact northPort_safe _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn SpellSafe t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ddlf_north2_tac,
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn SpellSafe (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_safe _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn SpellSafe (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_safe _
  · cases h; exact northPort_safe _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn SpellSafe t) :
    TileIn SpellSafe (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_safe _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; ddlf_north2_tac, allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by ddlf_north2_tac)

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn SpellSafe (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_safe _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn SpellSafe (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_safe _ _ _
  · cases h; exact northPort_safe _
  · cases h; exact resetStartSpell_safe _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn SpellSafe (stationPiece p s b) := by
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
theorem tileIn_serialTile {P : String → Prop} (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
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

theorem allIn_serialPiece {P : String → Prop} (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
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
    AllIn SpellSafe (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_safe p k
    · exact tailEdge_safe p k
    · intro d g hdg; cases hdg; exact tailFork_safe p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_safe p k
    · exact lowerStart_safe p k true
    · exact upperStart_safe p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_safe p k _
      · exact lowerEdge_safe p k _
      · intro d g hdg; cases hdg; exact westIn_safe p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : SpellSafe (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_safe p k
        · exact westEdge_safe p k _
      have hout : SpellSafe (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_safe p k _
        · exact westArrive_safe p k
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
      · exact westArrive_safe p k
      · exact lowerStart_safe p k false
      · exact upperStart_safe p k
  · apply allIn_serialPiece
    · exact upperStart_safe p k
    · exact headEdge_safe p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_safe p k


theorem allIn_boundarySafe (xs : List Move) (hxs : AllIn SpellSafe xs) :
    MovesIn BoundarySafe xs := by
  intro m hm e s h
  exact boundarySafe_head e s (Head.of_prefix (hxs m hm e s h).1)

theorem copyMap_boundarySafe (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) (hxs : AllIn SpellSafe xs) :
    MovesIn BoundarySafe (xs.map fun (q,t) => (q,Tile.Construction.Passes.Lift.CopyFamily.copyTile j μ t)) := by
  intro m hm e s h
  obtain ⟨⟨q,t⟩,ht,rfl⟩ := List.mem_map.mp hm
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile,GlueLift.liftTile_apply] at h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  exact boundarySafe_head e _ (Head.of_prefix ((hxs (q,t) ht e a ha).2 j μ))

theorem upward_north_safe (s : String) (hn : s.toList[7]? = some 'n') :
    BoundarySafe zp s := by
  constructor
  · intro q r j h
    rw [framedQuery,render_eq_frame] at h
    have hs := frame_char s j 7 'n' hn
    have hq := query_namespace q
    rcases hq with hq | hq
    all_goals
      have hquery := frame_char (querySpell q) r 7 _ hq
      rw [h,hs] at hquery
      contradiction
  · intro hz
    exact False.elim ((by decide : zp ≠ zm) hz)

theorem copy_nextLaunch_safe (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode) : BoundarySafe zp (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j μ) := by
  apply upward_north_safe
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
    repeat (apply char_append)
    decide
  · dsimp only [Tile.Construction.Travel.TrvRoute.trvLaunch,Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase]
    repeat (apply char_append)
    decide

theorem orderedPass_safe (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (μ : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    MovesIn BoundarySafe (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j μ bits) := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass]
  apply (movesIn_append BoundarySafe _ _).mpr
  constructor
  · intro m hm
    obtain ⟨⟨b,i⟩,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨q,t⟩,ht,rfl⟩ := List.mem_map.mp hm
    exact copyMap_boundarySafe j μ _ (allIn_stationPiece p _ b) (q,t) ht
  · exact setLastLaunch_preserves BoundarySafe _ _ (copy_nextLaunch_safe p j μ)
      (copyMap_boundarySafe j μ _ (allIn_routePieceN p .D bits.length))

/-- Every actual generator of the installed LFT family satisfies the
all-query exclusion and the downward-only TRAVEL gate exclusion. -/
theorem lft_family_safe : ∀ i, FaceIn BoundarySafe (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i) := by
  rintro ((⟨⟨p,state,b⟩,i⟩ | ⟨⟨p,k,n0⟩,i⟩) | ⟨⟨p,j,μ,n0,u,v⟩,i⟩) e str h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,lift1Family,Tile.Construction.Family.Family.union,Sum.elim_inl,
      shearedStationFamily] at h
    exact boundarySafe_shear _ (allIn_boundarySafe _ (allIn_stationPiece p state b)) _
      (List.getElem_mem i.isLt) e _ h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,lift1Family,Tile.Construction.Family.Family.union,Sum.elim_inl,
      Sum.elim_inr,shearedRouteFamily] at h
    exact boundarySafe_shear _ (allIn_boundarySafe _ (allIn_routePieceN p k _)) _
      (List.getElem_mem i.isLt) e _ h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,Tile.Construction.Family.Family.union,Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact boundarySafe_shear _ (orderedPass_safe p j μ _) _
      (List.getElem_mem i.isLt) e _ h

def lftComponent (j : Fin 4) : Tile.Construction.Family.Family String :=
  (Tile.Construction.Family.F0Four.lftTagged.frame (Tile.Construction.Family.FrameAction.standard String) j).lift
    Tile.Construction.Family.F0TaggedCore.render

theorem lft_query_empty (j r : Fin 4) (q : Query) (e : Direction 3) :
    (lftComponent j).fibre e (some (framedQuery q r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i))) e =
      some (framedQuery q r) at hf
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,Tile.Construction.Frames.Frozen.tile_apply] at hf
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hf
  exact (lft_family_safe i _ a ha).1 q r j (by simpa only [frozen_eq_frame] using he.symm)

theorem lft_gate_empty (j r : Fin 4) (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    (lftComponent j).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) (Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i))) zm =
      some (Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r)) at hf
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,Tile.Construction.Frames.Frozen.tile_apply,
    Tile.Construction.Passes.Delay.DepositTravelBoundary.zm_frame j] at hf
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hf
  exact (lft_family_safe i zm a ha).2 rfl μ p r j
    (by simpa only [frozen_eq_frame] using he.symm)

#check @lft_family_safe
#check @lft_query_empty
#check @lft_gate_empty
#print axioms SpellSafe
#print axioms Stable
#print axioms Stable.literal
#print axioms Stable.append
#print axioms stable_spellSafe
#print axioms short_key_spellSafe
#print axioms finalD_spellSafe
#print axioms loPrefix
#print axioms lo_formula
#print axioms lo_finalD_safe
#print axioms northPort_safe
#print axioms guidePort_safe
#print axioms resetPrefix
#print axioms resetD_safe
#print axioms resetStartSpell_safe
#print axioms resetStart_safe
#print axioms tailPrefix
#print axioms tailFork_safe
#print axioms tailEdge_safe
#print axioms lowerStart_safe
#print axioms lowerEdge_safe
#print axioms westIn_safe
#print axioms westEdge_safe
#print axioms westArrive_safe
#print axioms upperStart_safe
#print axioms headEdge_safe
#print axioms route_nextLaunch_safe
#print axioms TileIn
#print axioms AllIn
#print axioms allIn_nil
#print axioms allIn_cons
#print axioms allIn_append
#print axioms allIn_map
#print axioms allIn_flatMap
#print axioms tileIn_tile2
#print axioms tileIn_readerTile
#print axioms allIn_readerPiece
#print axioms allIn_rawStorePiece
#print axioms tileIn_changedStoreTile
#print axioms allIn_nativeStorePiece
#print axioms tileIn_returnTile
#print axioms tileIn_changedReturnTile
#print axioms tileIn_changedLoTile
#print axioms allIn_nativeReturnPiece
#print axioms tileIn_guideTile
#print axioms tileIn_forkTile
#print axioms allIn_stationPiece
#print axioms tileIn_serialTile
#print axioms allIn_serialPiece
#print axioms allIn_routePieceN
#print axioms allIn_boundarySafe
#print axioms copyMap_boundarySafe
#print axioms upward_north_safe
#print axioms copy_nextLaunch_safe
#print axioms orderedPass_safe
#print axioms lft_family_safe
#print axioms lftComponent
#print axioms lft_query_empty
#print axioms lft_gate_empty
end Tile.Construction.Passes.Delay.DepositLiftBoundary
