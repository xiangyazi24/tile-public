/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5Q6Lo3Q6EStructural
import all Init.Data.Bool
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice

@[expose] public section


/-!
# Exact even HEAD LN receiver in the actual direct-even station

The source family is Q6StructuralEvenStation.family. No numeric Q6E family,
codebook, source-stock equality, state scan or physical catalog is evaluated.
The non-reader proof follows the typed source constructors. Equality of the
LN0 spelling fixes the shared stem of both LN faces without decoding State.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarEvenHeadStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralSpelling Q6StructuralStore Q6StructuralNativeReturn
open Q6StructuralStationShift Q6StructuralStation Q6StructuralTail Q6StructuralGuide

attribute [local irreducible] Family.stock Inventory.stock

def query : String := labelSpell (.north (.ln false .head 0))

def receiver : PhysicalTile 3 String :=
  Q6StructuralEvenStation.spellTile (Q6StructuralEvenStation.reader .head false .ln)

/-- Keep only the typed LN identity, including an arbitrary tail wrapper. -/
private def lnKey : Label → Option (Parity × State × Fin 2)
  | .north (.ln p s i) => some (p,s,i)
  | .downDown l => lnKey l
  | _ => none

private def NoLN (t : PhysicalTile 3 Label) : Prop :=
  ∀ e, (t e).bind lnKey = none

/-- Observe a literal prefix without reducing its arbitrary suffix. -/
private theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

/-- Associate the fixed query prefix before observing any character. -/
private theorem query_prefix :
    query = "c43-r1-north[north17[base,ln[" ++
      (paritySpell false ++ "," ++ stateSpell false .head ++ "," ++
        toString (0 : Fin 2).val ++ "]" ++ "]]") := by
  change (("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell false ++ "," ++ stateSpell false .head ++ "," ++
      toString (0 : Fin 2).val ++ "]")) ++ "]]") = _
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" from rfl]
  simp only [String.append_assoc]

private theorem query_char0 : query.toList[0]? = some 'c' := by
  rw [query_prefix,
    prefix_char 0 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

private theorem query_char7 : query.toList[7]? = some 'n' := by
  rw [query_prefix,
    prefix_char 7 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

private theorem query_char22 : query.toList[22]? = some 'a' := by
  rw [query_prefix,
    prefix_char 22 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

private theorem query_char27 : query.toList[27]? = some 'n' := by
  rw [query_prefix,
    prefix_char 27 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

private theorem prefix_ne_query (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length)
    (hne : pre.toList[k]? ≠ query.toList[k]?) : pre ++ tail ≠ query := by
  intro he
  have hc := congrArg (fun text : String => text.toList[k]?) he
  rw [prefix_char k pre tail hk] at hc
  exact hne hc

private theorem wrapped_ne_query (l : Label) :
    labelSpell (.downDown l) ≠ query := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]") ≠ query
  simpa only [String.append_assoc] using
    prefix_ne_query 0 "z9-down[z9-down[" (labelSpell l ++ "]]")
      (by simp) (by rw [query_char0]; simp)

/-- Constructor-prefix separation is independent of every state/index payload. -/
private theorem noLN_label_ne_query (l : Label) (h : lnKey l = none) :
    Q6StructuralEvenStation.evenSpell l ≠ query := by
  cases l with
  | north n =>
    cases n with
    | ln p s i => cases h
    | lo p s n =>
      change (("c43-r1-north[north17[base," ++ ("lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "lo[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | bi p s =>
      change (("c43-r1-north[north17[base," ++ ("bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "bi[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | cp p s =>
      change (("c43-r1-north[north17[base," ++ ("cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "cp[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | branch p s b =>
      change (("c43-r1-north[north17[base," ++ ("branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "branch[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | q p s b =>
      change (("c43-r1-north[north17[base," ++ ("q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "q[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | d p s b =>
      change (("c43-r1-north[north17[base," ++ ("d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "d[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | sa p s b =>
      change (("c43-r1-north[north17[base," ++ ("sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "sa[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | store tr edge =>
      change (("c43-r1-north[north17[base," ++ ("store[" ++ transitionSpell tr ++ "," ++ storeEdgeSpell edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "store[")
          (transitionSpell tr ++ "," ++ storeEdgeSpell edge ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | northPath tr edge =>
      change (("c43-r1-north[north17[base," ++ ("np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "np[")
          (transitionSpell tr ++ "," ++ toString edge ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | evenJog tr edge =>
      change (("c43-r1-north[north17[base," ++ ("even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "even-jog[")
          (transitionSpell tr ++ "," ++ toString edge.val ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | evenDrop tr edge =>
      change (("c43-r1-north[north17[base," ++ ("even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "even-drop[")
          (transitionSpell tr ++ "," ++ toString edge.val ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | oddRepair tr edge =>
      change (("c43-r1-north[north17[base," ++ ("odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "odd-repair[")
          (transitionSpell tr ++ "," ++ toString edge ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | returnPath tr edge =>
      change (("c43-r1-north[north17[base," ++ ("return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "return[")
          (transitionSpell tr ++ "," ++ toString edge ++ "]" ++ "]]") (by simp) (by rw [query_char27]; simp)
    | bridge tr number outgoing =>
      change ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 22 "c43-r1-north[north17[bridge,"
          (transitionSpell tr ++ "," ++ toString number.val ++ "," ++
            (if outgoing then "out" else "in") ++ "]]")
          (by simp) (by rw [query_char22]; simp)
  | downDown l => exact wrapped_ne_query l
  | guide p s port =>
    cases port with
    | entrance =>
      change ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 7 "c43-r1-guide-in[" (paritySpell p ++ "," ++ sourceName s ++ "]")
          (by simp) (by rw [query_char7]; simp)
    | edge i =>
      change ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ toString i.val ++ "]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 7 "c43-r1-edge[guide," (paritySpell p ++ "," ++ sourceName s ++ "," ++ toString i.val ++ "]")
          (by simp) (by rw [query_char7]; simp)
    | fork =>
      change ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 7 "c43-r1-guide-fork[" (paritySpell p ++ "," ++ sourceName s ++ "]")
          (by simp) (by rw [query_char7]; simp)
  | entryRoute =>
    change "c43-r1-Q6SER[entry-route]" ≠ query
    simpa only [String.append_empty] using
      prefix_ne_query 7 "c43-r1-Q6SER[entry-route]" ""
        (by simp) (by rw [query_char7]; simp)
  | resetStart p key =>
    change ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-reset-start[" (paritySpell p ++ "," ++ resetKeySpell key ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | doubleIn p s b =>
    change ("c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-Q6SER-double-in[" (paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | doubleOut p s b =>
    change ("c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-Q6SER-double-out[" (paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | doubleEdge p s b i =>
    change ("c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "," ++ toString i.val ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-edge[Q6SER,double-store," (paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "," ++ toString i.val ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | markIn p s =>
    change ("c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-Q6SEAL-mark[" (guidePortSpell p s .entrance ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | markEdge p s i =>
    change ("c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++ "," ++ toString i ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-edge[Q6SEAL,mark," (guidePortSpell p s .entrance ++ "," ++ toString i ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | backwriteIn =>
    change "c43-r1-Q6SER[backwrite,e,in]" ≠ query
    simpa only [String.append_empty] using
      prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,in]" ""
        (by simp) (by rw [query_char7]; simp)
  | backwriteEdge i =>
    change ("c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-edge[Q6SER,backwrite,o," (toString i.val ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | backwriteResume =>
    change "c43-r1-Q6SER[backwrite,e,resume]" ≠ query
    simpa only [String.append_empty] using
      prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,resume]" ""
        (by simp) (by rw [query_char7]; simp)

private theorem noLN_port_ne_query (g : Option Label) (h : g.bind lnKey = none) :
    g.map Q6StructuralEvenStation.evenSpell ≠ some query := by
  intro hf
  obtain ⟨l, hg, hl⟩ := Option.map_eq_some_iff.mp hf
  have hk : lnKey l = none := by simpa only [hg, Option.bind_some] using h
  exact noLN_label_ne_query l hk hl

private theorem noLN_tile_ne_query (t : PhysicalTile 3 Label) (h : NoLN t)
    (e : Direction 3) : Q6StructuralEvenStation.spellTile t e ≠ some query :=
  noLN_port_ne_query (t e) (h e)

private theorem wrap_noLN (s : State) (t : PhysicalTile 3 Label)
    (h : NoLN t) : NoLN (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, lnKey] using h e
  · exact h e

private theorem northRun_noLN (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    NoLN (northRunTile false s b i) := by
  intro e
  unfold northRunTile tile2
  split_ifs <;> rfl

private theorem rawStore_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ rawStorePiece false s b) : NoLN t := by
  have hh : ∀ a ∈ rawStorePiece false s b, NoLN a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | (intro a ha; exact False.elim (List.not_mem_nil ha))
      | (intro i hi; exact northRun_noLN s b i)
      | (intro e
         try simp only [startTile, bridgeStartTile, northCornerTile, northRunTile,
           Bool.false_eq_true, ↓reduceIte, tile2]
         split_ifs <;> rfl)
  exact hh (q,t) hm

private theorem shiftedStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (shiftedStoreTile false s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

private theorem nativeStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeStoreTile false s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

private theorem shiftedStore_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece false s b) :
    NoLN (nativeStoreTile false s b q t) := by
  apply nativeStoreTile_noLN
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_flatMap.mp h
  have ht := rawStore_noLN s b q0 t0 hm
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases he with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noLN s b q0 t0 ht
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLN s b q0 t0 ht

private theorem double_noLN (s : State) (b : Bool) (i : Fin 28) :
    NoLN (Q6StructuralEvenStation.doubleTile s b i) := by
  intro e
  unfold Q6StructuralEvenStation.doubleTile
  split_ifs <;> rfl

private theorem returnTile_noLN (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoLN (shiftedReturnTile false s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem nativeReturnTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeReturnTile false s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

private theorem shiftedReturn_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece false s b) :
    NoLN (nativeReturnTile false s b q t) := by
  apply nativeReturnTile_noLN
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      exact returnTile_noLN s b i
    · rcases he with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases he with ⟨rfl,rfl⟩
    exact returnTile_noLN s b i

private theorem shiftedLo_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail false s b) :
    NoLN (nativeLoTile false s b q t) := by
  have hn : NoLN t := by
    simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      intro e
      simp only [tile2]
      split_ifs <;> rfl
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noLN s t hn e

private theorem marker_noLN (s : State) (i : Fin 90) :
    NoLN (markerTile false s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem guide_noLN (s : State) (b : Bool)
    (q : Position 3) (i : Fin 63) :
    NoLN (firstGuideTile false s b q (guideTile false (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noLN (s : State) (b : Bool) :
    NoLN (forkTile false s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

/-- Reindex the real even source before looking at physical label equality. -/
private theorem native_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralEvenStation.native s b) :
    (∃ r : Role, t = Q6StructuralEvenStation.reader s b r) ∨ NoLN t := by
  simp only [Q6StructuralEvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    exact Or.inl ⟨r, (congrArg Prod.snd he).symm⟩
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noLN s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLN s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noLN s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noLN s b q0 t0 hm

private theorem backwriteIn_ne_query :
    Q6StructuralEvenStation.backwriteIn ≠ query := by
  change "c43-r1-Q6SER[backwrite,e,in]" ≠ query
  simpa only [String.append_empty] using
    prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,in]" ""
      (by simp) (by rw [query_char7]; simp)

private theorem backwriteResume_ne_query :
    Q6StructuralEvenStation.backwriteResume ≠ query := by
  change "c43-r1-Q6SER[backwrite,e,resume]" ≠ query
  simpa only [String.append_empty] using
    prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,resume]" ""
      (by simp) (by rw [query_char7]; simp)

private theorem backwriteEdge_ne_query (i : Nat) :
    Q6StructuralEvenStation.backwriteEdge i ≠ query := by
  change ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]") ≠ query
  simpa only [String.append_assoc] using
    prefix_ne_query 7 "c43-r1-edge[Q6SER,backwrite,e," (toString i ++ "]")
      (by simp) (by rw [query_char7]; simp)

private theorem detour_no_query (i : Fin Q6StructuralEvenStation.detour.length)
    (e : Direction 3) : Q6StructuralEvenStation.detourTile i e ≠ some query := by
  intro hf
  unfold Q6StructuralEvenStation.detourTile at hf
  beta_reduce at hf
  split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
  all_goals first
    | exact backwriteIn_ne_query hf
    | exact backwriteEdge_ne_query _ hf
    | exact backwriteResume_ne_query hf

private theorem station_query_reader (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q,t) ∈ Q6StructuralEvenStation.stationPiece s b)
    (hf : t xm = some query) :
    ∃ r : Role, t = Q6StructuralEvenStation.spellTile
      (Q6StructuralEvenStation.reader s b r) := by
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp hm
    cases he
    rcases List.mem_append.mp hsource with hn | hn
    · rcases native_reader_or_noLN s b q0 t0 hn with ⟨r,hr⟩ | hn
      · exact ⟨r, congrArg Q6StructuralEvenStation.spellTile hr⟩
      · exact False.elim (noLN_tile_ne_query t0 hn xm hf)
    · split_ifs at hn
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hn
        cases he
        exact False.elim (noLN_tile_ne_query _ (marker_noLN (step s b).2 i) xm hf)
      · simp at hn
  · split_ifs at hm
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
      cases he
      exact False.elim (detour_no_query i xm hf)
    · simp at hm
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp hm
    cases he
    rcases List.mem_append.mp hsource with hg | hg
    · obtain ⟨⟨q1,t1⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0
      cases he
      exact False.elim (noLN_tile_ne_query _ (guide_noLN s b _ i) xm hf)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      cases hg
      exact False.elim (noLN_tile_ne_query _ (fork_noLN s b) xm hf)

/-- All non-LN/PB reader roles avoid LN even after the direct-even LU fix. -/
private theorem reader_xm_key (s : State) (b : Bool) (r : Role) :
    ((Q6StructuralEvenStation.reader s b r) xm).bind lnKey =
      match r with
      | .ln => some (false,s,0)
      | .pb => some (false,s,1)
      | _ => none := by
  cases r <;> cases b
  all_goals
    by_cases hs : s = .head
    · subst s
      simp [Q6StructuralEvenStation.reader, readerTile, rawTile, hasTail, lnKey,
        xm, xp, ym, yp, zm, zp]
    · cases ht : hasTail s <;>
        simp [Q6StructuralEvenStation.reader, readerTile, rawTile, hs, ht, lnKey,
          xm, xp, ym, yp, zm, zp]

private def lnStem (s : State) : String :=
  "c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell false ++ "," ++ stateSpell false s)

private theorem ln_render (s : State) (i : Fin 2) :
    labelSpell (.north (.ln false s i)) =
      lnStem s ++ ("," ++ toString i.val ++ "]]]") := by
  change
    (("c43-r1-north[north17[base," ++
      ("ln[" ++ paritySpell false ++ "," ++ stateSpell false s ++ "," ++
        toString i.val ++ "]")) ++ "]]") =
      ("c43-r1-north[north17[base," ++
        ("ln[" ++ paritySpell false ++ "," ++ stateSpell false s)) ++
          ("," ++ toString i.val ++ "]]]")
  rw [show "]]]" = "]" ++ "]]" from rfl]
  simp only [String.append_assoc]

private theorem ln_one_ne_query (s : State) :
    labelSpell (.north (.ln false s 1)) ≠ query := by
  intro h
  change labelSpell (.north (.ln false s 1)) =
    labelSpell (.north (.ln false .head 0)) at h
  rw [ln_render, ln_render] at h
  have hc := congrArg (fun a : String => a.toList.reverse[3]?) h
  simp only [String.toList_append, List.reverse_append] at hc
  change (some '1' : Option Char) = some '0' at hc
  have hn := congrArg Char.toNat (Option.some.inj hc)
  change (49 : Nat) = 48 at hn
  cases hn

private theorem pb_no_query (s : State) (b : Bool) :
    Q6StructuralEvenStation.spellTile (Q6StructuralEvenStation.reader s b .pb) xm ≠
      some query := by
  intro hf
  cases ht : hasTail s <;>
    simp [Q6StructuralEvenStation.spellTile, Q6StructuralEvenStation.reader,
      readerTile, rawTile, Q6StructuralEvenStation.evenSpell, ht, xm, xp, zm] at hf
  · exact ln_one_ne_query s hf
  · exact wrapped_ne_query _ hf

private theorem reader_query_role (s : State) (b : Bool) (r : Role)
    (hf : Q6StructuralEvenStation.spellTile
      (Q6StructuralEvenStation.reader s b r) xm = some query) : r = .ln := by
  cases r <;> first
    | rfl
    | exact False.elim (pb_no_query s b hf)
    | exact False.elim (noLN_port_ne_query _ (by rw [reader_xm_key]) hf)

private theorem ln_physical_of_input (s : State) (b : Bool)
    (hf : Q6StructuralEvenStation.spellTile
      (Q6StructuralEvenStation.reader s b .ln) xm = some query) :
    Q6StructuralEvenStation.spellTile
      (Q6StructuralEvenStation.reader s b .ln) = receiver := by
  cases ht : hasTail s
  · have he : labelSpell (.north (.ln false s 0)) =
        labelSpell (.north (.ln false .head 0)) := by
      simpa [Q6StructuralEvenStation.spellTile, Q6StructuralEvenStation.reader,
        readerTile, rawTile, Q6StructuralEvenStation.evenSpell, query, ht, xm, xp, zm]
        using hf
    rw [ln_render, ln_render] at he
    have hs : lnStem s = lnStem .head := (String.append_left_inj _).mp he
    funext e
    by_cases hx : e = xm <;> by_cases hp : e = xp <;>
      simp_all [receiver, Q6StructuralEvenStation.spellTile,
        Q6StructuralEvenStation.reader, readerTile, rawTile,
        Q6StructuralEvenStation.evenSpell, hasTail, ht, ln_render, xm, xp, zm]
  · have he : labelSpell (.downDown (.north (.ln false s 0))) = query := by
      simpa [Q6StructuralEvenStation.spellTile, Q6StructuralEvenStation.reader,
        readerTile, rawTile, Q6StructuralEvenStation.evenSpell, ht, xm, xp, zm]
        using hf
    exact False.elim (wrapped_ne_query _ he)

/-- Source membership retains station, bit, and actual placement before quotienting. -/
theorem mem_station_iff (t : PhysicalTile 3 String) :
    t ∈ Q6StructuralEvenStation.family.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3),
        (q,t) ∈ Q6StructuralEvenStation.stationPiece s b := by
  change t ∈ Q6StructuralEvenStation.recipe.family.stock ↔ _
  rw [Q6StructuralIndex.Recipe.family_stock, Q6StructuralIndex.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨i,rfl⟩
    let cell := (Q6StructuralEvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
    exact ⟨i.1.1, i.1.2, cell.1, List.getElem_mem i.2.isLt⟩
  · rintro ⟨s,b,q,hm⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    refine ⟨⟨(s,b), ⟨i,hi⟩⟩, ?_⟩
    exact congrArg Prod.snd he

theorem receiver_unique (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock)
    (hf : t xm = some query) : t = receiver := by
  obtain ⟨s,b,q,hm⟩ := (mem_station_iff t).mp ht
  obtain ⟨r,hr⟩ := station_query_reader s b q t hm hf
  rw [hr] at hf ⊢
  have hrole := reader_query_role s b r hf
  subst r
  exact ln_physical_of_input s b hf

theorem receiver_input : receiver xm = some query := by
  rfl

theorem receiver_bit_independent (b : Bool) :
    Q6StructuralEvenStation.spellTile
      (Q6StructuralEvenStation.reader .head b .ln) = receiver := by
  rfl

theorem receiver_member : receiver ∈ Q6StructuralEvenStation.family.stock := by
  apply (mem_station_iff receiver).mpr
  refine ⟨.head, false, readerPos false .ln, ?_⟩
  have hr : (readerPos false .ln, Q6StructuralEvenStation.reader .head false .ln) ∈
      Q6StructuralEvenStation.native .head false := by
    simp only [Q6StructuralEvenStation.native, List.mem_append]
    apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inl
    exact List.mem_map.mpr ⟨.ln, by simp, rfl⟩
  have hn : (readerPos false .ln, Q6StructuralEvenStation.reader .head false .ln) ∈
      Q6StructuralEvenStation.native .head false ++
        (if hasTail .head then markerPiece false (step .head false).2 else []) :=
    List.mem_append_left _ hr
  have hs : (readerPos false .ln, receiver) ∈
      (Q6StructuralEvenStation.native .head false ++
        (if hasTail .head then markerPiece false (step .head false).2 else [])).map
          (fun (q,t) => (q,Q6StructuralEvenStation.spellTile t)) :=
    List.mem_map.mpr ⟨_, hn, rfl⟩
  unfold Q6StructuralEvenStation.stationPiece
  exact List.mem_append_left _ (List.mem_append_left _ hs)

/-- Full local xm fibre in the actual source-role even station. -/
theorem station_fibre :
    Q6StructuralEvenStation.family.fibre xm (some query) = {receiver} := by
  ext t
  constructor
  · intro ht
    obtain ⟨hm,hf⟩ := Family.mem_fibre.mp ht
    exact Finset.mem_singleton.mpr (receiver_unique t hm hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact Family.mem_fibre.mpr ⟨receiver_member, receiver_input⟩

end Tile.Section4.Round3.R5StarEvenHeadStation

#check Tile.Section4.Round3.R5StarEvenHeadStation.station_fibre
#print axioms Tile.Section4.Round3.R5StarEvenHeadStation.station_fibre
