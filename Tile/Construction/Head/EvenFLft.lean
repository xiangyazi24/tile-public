/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Head.EvenFTrvDelay
import all Init.Data.Repr

@[expose] public section


/-! Fixed-literal byte checks
are explicit mismatch witnesses; no source stock is inspected. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Reader
open Tile.Construction.Passes.Lift.Lft1Store
open Tile.Construction.Passes.Lift.Lft1Return
open Tile.Construction.Passes.Lift.Lft1Guide
open Tile.Construction.Passes.Lift.Lft1Station
open Tile.Construction.Passes.Lift.Lft1Route
open Tile.Construction.Passes.Lift.Lft1Shear

open Lean Elab Tactic Meta in
/-- A checked witness for each possible byte start in a fixed spelling prefix.
The search is only over the two literal strings in the goal, never over tiles. -/
elab "eh_no_start_piece" : tactic => withMainContext do
  evalTactic (← `(tactic| try simp only [String.reduceAppend]))
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let args := t.getAppArgs
  unless t.isAppOfArity ``Tile.Construction.Seed.RootedNative.NoStartIn 2 do
    throwError "eh_no_start_piece: expected NoStartIn on two literal strings"
  let .lit (.strVal p) := args[0]! |
    throwError "eh_no_start_piece: prefix is not a literal"
  let .lit (.strVal pat) := args[1]! |
    throwError "eh_no_start_piece: pattern is not a literal"
  let ps := p.toByteArray
  let ts := pat.toByteArray
  let mut script := s!"(\n  intro q hq\n  change q < {ps.size} at hq\n  interval_cases q\n"
  for q in [:ps.size] do
    let mut found : Option Nat := none
    for k in [:ts.size] do
      if q + k < ps.size then
        if ps[q + k]! != ts[k]! then
          found := some k
          break
    let some k := found |
      throwError "eh_no_start_piece: no mismatch before prefix end at byte {q}"
    let x := (ps[q + k]!).toNat
    let y := (ts[k]!).toNat
    script := script ++ s!"  · refine ⟨{k}, ?_, ?_, ?_⟩\n"
    script := script ++ s!"    · change {k} < {ts.size}; omega\n"
    script := script ++ s!"    · change {q} + {k} < {ps.size}; omega\n"
    script := script ++ "    · intro he\n"
    script := script ++ "      have hn := congrArg (fun z : Option UInt8 => z.map UInt8.toNat) he\n"
    script := script ++ s!"      change some {x} = some {y} at hn\n"
    script := script ++ "      have hn' := Option.some.inj hn\n      omega\n"
  script := script ++ ")"
  match Parser.runParserCategory (← getEnv) `tactic script with
  | .error e => throwError "eh_no_start_piece: {e}"
  | .ok stx => evalTactic stx

/-! ## Patterns that cannot start inside a literal -/

theorem ba_left (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b)[i]? = a[i]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos a i h, ByteArray.getElem_append_left h]

theorem ba_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b)[i]? = b[i - a.size]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have h'' : i - a.size < b.size := by omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos b (i - a.size) h'',
    ByteArray.getElem_append_right h]

/-- A pattern that can start neither inside `h` nor inside `x` cannot start inside `h ++ x`
(each start position already disagrees inside its own piece). -/
theorem noStartIn_append {h x pat : String} (hh : NoStartIn h pat) (hx : NoStartIn x pat) :
    NoStartIn (h ++ x) pat := by
  intro q hq
  rw [String.toByteArray_append, ByteArray.size_append] at hq
  rw [String.toByteArray_append, ByteArray.size_append]
  by_cases hlt : q < h.toByteArray.size
  · obtain ⟨k, hk, hqk, hne⟩ := hh q hlt
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_left _ _ _ hqk]
    exact hne
  · obtain ⟨k, hk, hqk, hne⟩ := hx (q - h.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_right _ _ _ (by omega) (by omega)]
    have e : q + k - h.toByteArray.size = q - h.toByteArray.size + k := by omega
    rw [e]
    exact hne

open Lean Elab Tactic Meta in
/-- Factor a fixed ASCII literal into independently checked short pieces.
Only bytes of the two literal strings are inspected. The composition theorem
keeps each mismatch in its own piece, so no controller or stock is reduced. -/
elab "eh_no_start" : tactic => withMainContext do
  evalTactic (← `(tactic| try simp only [String.reduceAppend]))
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Tile.Construction.Seed.RootedNative.NoStartIn 2 do
    throwError "eh_no_start: expected NoStartIn on literal strings"
  let args := t.getAppArgs
  let .lit (.strVal p) := args[0]! |
    throwError "eh_no_start: prefix is not a literal"
  let .lit (.strVal pat) := args[1]! |
    throwError "eh_no_start: pattern is not a literal"
  unless p.toList.all (fun c => c.toNat == c.toNat % 128) do
    throwError "eh_no_start: expected an ASCII constructor literal"
  let ps := p.toByteArray
  let ts := pat.toByteArray
  let mut witnesses : Array Nat := #[]
  for q in [:ps.size] do
    let mut found : Option Nat := none
    for k in [:ts.size] do
      if q + k < ps.size then
        if ps[q + k]! != ts[k]! then
          found := some k
          break
    let some k := found |
      throwError "eh_no_start: no mismatch inside the prefix at byte {q}"
    witnesses := witnesses.push k
  let mut pieces : Array String := #[]
  let mut start := 0
  while start < ps.size do
    let mut stop := min (start + 4) ps.size
    let mut q := start
    while q < stop do
      stop := max stop (q + witnesses[q]! + 1)
      q := q + 1
    pieces := pieces.push (String.ofList ((p.toList.drop start).take (stop - start)))
    start := stop
  if pieces.size ≤ 1 then
    evalTactic (← `(tactic| eh_no_start_piece))
  else
    let mut spelling := reprStr (pieces[pieces.size - 1]!)
    let mut proof := s!"(show NoStartIn {spelling} {reprStr pat} from by eh_no_start_piece)"
    for i in (List.range (pieces.size - 1)).reverse do
      let piece := reprStr (pieces[i]!)
      proof :=
          s!"(@noStartIn_append {piece} {spelling} {reprStr pat} (by eh_no_start_piece) {proof})"
      spelling := s!"({piece} ++ {spelling})"
    let script := s!"(change NoStartIn {spelling} {reprStr pat}; exact {proof})"
    match Parser.runParserCategory (← getEnv) `tactic script with
    | .error e => throwError "eh_no_start: {e}"
    | .ok stx => evalTactic stx

theorem Pre.append {ℓ : String} (h : Pre ℓ) (x : String) : Pre (ℓ ++ x) :=
  ((Stem.lit h).append x).pre

/-! ## Rename-stable stems -/

/-- A literal with a separated stem in which no LFT1 renaming pattern can start. -/
abbrev LftGood (p : String) : Prop :=
  Pre p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

/-- A constructor head: `h ++ "L"` has a separated stem and no renaming pattern starts inside
`h`. -/
abbrev LHead (h : String) : Prop :=
  Pre (h ++ "L") ∧ NoStartIn h "LFT1.END.LFT1D" ∧ NoStartIn h "LFT1D"

/-! ## Reusable fixed-prefix certificates

Each literal absence proof is checked in its own small declaration.
The large port and route proofs reuse these constants and never repeat
byte-position certificate elaboration for the same constructor prefix.
-/

private theorem fixed_good_00_long : NoStartIn "c43-r1-north[north17[base,lo" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_00_short : NoStartIn "c43-r1-north[north17[base,lo" "LFT1D" := by
  eh_no_start

private theorem fixed_good_00 : LftGood "c43-r1-north[north17[base,lo" :=
  ⟨by eh_stem_lit, fixed_good_00_long, fixed_good_00_short⟩

private theorem fixed_good_01_long : NoStartIn "c43-r1-north[north17[base,b" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_01_short : NoStartIn "c43-r1-north[north17[base,b" "LFT1D" := by
  eh_no_start

private theorem fixed_good_01 : LftGood "c43-r1-north[north17[base,b" :=
  ⟨by eh_stem_lit, fixed_good_01_long, fixed_good_01_short⟩

private theorem fixed_good_02_long : NoStartIn "c43-r1-north[north17[base,c" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_02_short : NoStartIn "c43-r1-north[north17[base,c" "LFT1D" := by
  eh_no_start

private theorem fixed_good_02 : LftGood "c43-r1-north[north17[base,c" :=
  ⟨by eh_stem_lit, fixed_good_02_long, fixed_good_02_short⟩

private theorem fixed_good_03_long : NoStartIn "c43-r1-north[north17[base,q" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_03_short : NoStartIn "c43-r1-north[north17[base,q" "LFT1D" := by
  eh_no_start

private theorem fixed_good_03 : LftGood "c43-r1-north[north17[base,q" :=
  ⟨by eh_stem_lit, fixed_good_03_long, fixed_good_03_short⟩

private theorem fixed_good_04_long : NoStartIn "c43-r1-north[north17[base,d" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_04_short : NoStartIn "c43-r1-north[north17[base,d" "LFT1D" := by
  eh_no_start

private theorem fixed_good_04 : LftGood "c43-r1-north[north17[base,d" :=
  ⟨by eh_stem_lit, fixed_good_04_long, fixed_good_04_short⟩

private theorem fixed_good_05_long : NoStartIn "c43-r1-north[north17[base,s" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_05_short : NoStartIn "c43-r1-north[north17[base,s" "LFT1D" := by
  eh_no_start

private theorem fixed_good_05 : LftGood "c43-r1-north[north17[base,s" :=
  ⟨by eh_stem_lit, fixed_good_05_long, fixed_good_05_short⟩

private theorem fixed_good_06_long : NoStartIn "c43-r1-north[north17[base,n" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_06_short : NoStartIn "c43-r1-north[north17[base,n" "LFT1D" := by
  eh_no_start

private theorem fixed_good_06 : LftGood "c43-r1-north[north17[base,n" :=
  ⟨by eh_stem_lit, fixed_good_06_long, fixed_good_06_short⟩

private theorem fixed_good_07_long : NoStartIn "c43-r1-north[north17[base,e" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_07_short : NoStartIn "c43-r1-north[north17[base,e" "LFT1D" := by
  eh_no_start

private theorem fixed_good_07 : LftGood "c43-r1-north[north17[base,e" :=
  ⟨by eh_stem_lit, fixed_good_07_long, fixed_good_07_short⟩

private theorem fixed_good_08_long : NoStartIn "c43-r1-north[north17[base,o" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_08_short : NoStartIn "c43-r1-north[north17[base,o" "LFT1D" := by
  eh_no_start

private theorem fixed_good_08 : LftGood "c43-r1-north[north17[base,o" :=
  ⟨by eh_stem_lit, fixed_good_08_long, fixed_good_08_short⟩

private theorem fixed_good_09_long : NoStartIn "c43-r1-north[north17[base,r" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_09_short : NoStartIn "c43-r1-north[north17[base,r" "LFT1D" := by
  eh_no_start

private theorem fixed_good_09 : LftGood "c43-r1-north[north17[base,r" :=
  ⟨by eh_stem_lit, fixed_good_09_long, fixed_good_09_short⟩

private theorem fixed_good_10_long : NoStartIn "c43-r1-north[north17[base,ln[o"
    "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_10_short : NoStartIn "c43-r1-north[north17[base,ln[o" "LFT1D" := by
  eh_no_start

private theorem fixed_good_10 : LftGood "c43-r1-north[north17[base,ln[o" :=
  ⟨by eh_stem_lit, fixed_good_10_long, fixed_good_10_short⟩

private theorem fixed_good_11_long : NoStartIn "c43-r1-north[north17[br" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_11_short : NoStartIn "c43-r1-north[north17[br" "LFT1D" := by
  eh_no_start

private theorem fixed_good_11 : LftGood "c43-r1-north[north17[br" :=
  ⟨by eh_stem_lit, fixed_good_11_long, fixed_good_11_short⟩

private theorem fixed_good_12_long : NoStartIn "c43-r1-g" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_12_short : NoStartIn "c43-r1-g" "LFT1D" := by
  eh_no_start

private theorem fixed_good_12 : LftGood "c43-r1-g" :=
  ⟨by eh_stem_lit, fixed_good_12_long, fixed_good_12_short⟩

private theorem fixed_good_13_long : NoStartIn "c43-r1-e" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_13_short : NoStartIn "c43-r1-e" "LFT1D" := by
  eh_no_start

private theorem fixed_good_13 : LftGood "c43-r1-e" :=
  ⟨by eh_stem_lit, fixed_good_13_long, fixed_good_13_short⟩

private theorem fixed_good_14_long : NoStartIn "c43-r1-r" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_14_short : NoStartIn "c43-r1-r" "LFT1D" := by
  eh_no_start

private theorem fixed_good_14 : LftGood "c43-r1-r" :=
  ⟨by eh_stem_lit, fixed_good_14_long, fixed_good_14_short⟩

private theorem fixed_good_15_long : NoStartIn "c43-r1-s" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_15_short : NoStartIn "c43-r1-s" "LFT1D" := by
  eh_no_start

private theorem fixed_good_15 : LftGood "c43-r1-s" :=
  ⟨by eh_stem_lit, fixed_good_15_long, fixed_good_15_short⟩

private theorem fixed_good_16_long : NoStartIn "c43-r1-edge[tail" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_16_short : NoStartIn "c43-r1-edge[tail" "LFT1D" := by
  eh_no_start

private theorem fixed_good_16 : LftGood "c43-r1-edge[tail" :=
  ⟨by eh_stem_lit, fixed_good_16_long, fixed_good_16_short⟩

private theorem fixed_good_17_long : NoStartIn "c43-r1-reset-tail-fork" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_17_short : NoStartIn "c43-r1-reset-tail-fork" "LFT1D" := by
  eh_no_start

private theorem fixed_good_17 : LftGood "c43-r1-reset-tail-fork" :=
  ⟨by eh_stem_lit, fixed_good_17_long, fixed_good_17_short⟩

private theorem fixed_good_18_long : NoStartIn "c43-r1-reset-lower" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_18_short : NoStartIn "c43-r1-reset-lower" "LFT1D" := by
  eh_no_start

private theorem fixed_good_18 : LftGood "c43-r1-reset-lower" :=
  ⟨by eh_stem_lit, fixed_good_18_long, fixed_good_18_short⟩

private theorem fixed_good_19_long : NoStartIn "c43-r1-edge[lower" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_19_short : NoStartIn "c43-r1-edge[lower" "LFT1D" := by
  eh_no_start

private theorem fixed_good_19 : LftGood "c43-r1-edge[lower" :=
  ⟨by eh_stem_lit, fixed_good_19_long, fixed_good_19_short⟩

private theorem fixed_good_20_long : NoStartIn "c43-r1-reset-west-in" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_20_short : NoStartIn "c43-r1-reset-west-in" "LFT1D" := by
  eh_no_start

private theorem fixed_good_20 : LftGood "c43-r1-reset-west-in" :=
  ⟨by eh_stem_lit, fixed_good_20_long, fixed_good_20_short⟩

private theorem fixed_good_21_long : NoStartIn "c43-r1-edge[west" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_21_short : NoStartIn "c43-r1-edge[west" "LFT1D" := by
  eh_no_start

private theorem fixed_good_21 : LftGood "c43-r1-edge[west" :=
  ⟨by eh_stem_lit, fixed_good_21_long, fixed_good_21_short⟩

private theorem fixed_good_22_long : NoStartIn "c43-r1-reset-arrive" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_22_short : NoStartIn "c43-r1-reset-arrive" "LFT1D" := by
  eh_no_start

private theorem fixed_good_22 : LftGood "c43-r1-reset-arrive" :=
  ⟨by eh_stem_lit, fixed_good_22_long, fixed_good_22_short⟩

private theorem fixed_good_23_long : NoStartIn "c43-r1-reset-upper" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_23_short : NoStartIn "c43-r1-reset-upper" "LFT1D" := by
  eh_no_start

private theorem fixed_good_23 : LftGood "c43-r1-reset-upper" :=
  ⟨by eh_stem_lit, fixed_good_23_long, fixed_good_23_short⟩

private theorem fixed_good_24_long : NoStartIn "c43-r1-edge[head" "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_good_24_short : NoStartIn "c43-r1-edge[head" "LFT1D" := by
  eh_no_start

private theorem fixed_good_24 : LftGood "c43-r1-edge[head" :=
  ⟨by eh_stem_lit, fixed_good_24_long, fixed_good_24_short⟩

private theorem fixed_head_00_long : NoStartIn "c43-r1-north[north17[base,ln[e,e:k"
    "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_head_00_short : NoStartIn "c43-r1-north[north17[base,ln[e,e:k" "LFT1D" := by
  eh_no_start

private theorem fixed_head_00 : LHead "c43-r1-north[north17[base,ln[e,e:k" :=
  ⟨by change Pre "c43-r1-north[north17[base,ln[e,e:kL"; eh_stem_lit,
    fixed_head_00_long, fixed_head_00_short⟩

private theorem fixed_head_01_long : NoStartIn "c43-r1-reset-start[e," "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_head_01_short : NoStartIn "c43-r1-reset-start[e," "LFT1D" := by
  eh_no_start

private theorem fixed_head_01 : LHead "c43-r1-reset-start[e," :=
  ⟨by change Pre "c43-r1-reset-start[e,L"; eh_stem_lit,
    fixed_head_01_long, fixed_head_01_short⟩

private theorem fixed_head_02_long : NoStartIn "c43-r1-reset-start[o," "LFT1.END.LFT1D" := by
  eh_no_start

private theorem fixed_head_02_short : NoStartIn "c43-r1-reset-start[o," "LFT1D" := by
  eh_no_start

private theorem fixed_head_02 : LHead "c43-r1-reset-start[o," :=
  ⟨by change Pre "c43-r1-reset-start[o,L"; eh_stem_lit,
    fixed_head_02_long, fixed_head_02_short⟩

open Lean Elab Tactic Meta in
elab "eh_fixed_good" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let .lit (.strVal p) := t.appArg! |
    throwError "eh_fixed_good: expected a literal prefix"
  match p with
  | "c43-r1-north[north17[base,lo" => evalTactic (← `(tactic| exact fixed_good_00))
  | "c43-r1-north[north17[base,b" => evalTactic (← `(tactic| exact fixed_good_01))
  | "c43-r1-north[north17[base,c" => evalTactic (← `(tactic| exact fixed_good_02))
  | "c43-r1-north[north17[base,q" => evalTactic (← `(tactic| exact fixed_good_03))
  | "c43-r1-north[north17[base,d" => evalTactic (← `(tactic| exact fixed_good_04))
  | "c43-r1-north[north17[base,s" => evalTactic (← `(tactic| exact fixed_good_05))
  | "c43-r1-north[north17[base,n" => evalTactic (← `(tactic| exact fixed_good_06))
  | "c43-r1-north[north17[base,e" => evalTactic (← `(tactic| exact fixed_good_07))
  | "c43-r1-north[north17[base,o" => evalTactic (← `(tactic| exact fixed_good_08))
  | "c43-r1-north[north17[base,r" => evalTactic (← `(tactic| exact fixed_good_09))
  | "c43-r1-north[north17[base,ln[o" => evalTactic (← `(tactic| exact fixed_good_10))
  | "c43-r1-north[north17[br" => evalTactic (← `(tactic| exact fixed_good_11))
  | "c43-r1-g" => evalTactic (← `(tactic| exact fixed_good_12))
  | "c43-r1-e" => evalTactic (← `(tactic| exact fixed_good_13))
  | "c43-r1-r" => evalTactic (← `(tactic| exact fixed_good_14))
  | "c43-r1-s" => evalTactic (← `(tactic| exact fixed_good_15))
  | "c43-r1-edge[tail" => evalTactic (← `(tactic| exact fixed_good_16))
  | "c43-r1-reset-tail-fork" => evalTactic (← `(tactic| exact fixed_good_17))
  | "c43-r1-reset-lower" => evalTactic (← `(tactic| exact fixed_good_18))
  | "c43-r1-edge[lower" => evalTactic (← `(tactic| exact fixed_good_19))
  | "c43-r1-reset-west-in" => evalTactic (← `(tactic| exact fixed_good_20))
  | "c43-r1-edge[west" => evalTactic (← `(tactic| exact fixed_good_21))
  | "c43-r1-reset-arrive" => evalTactic (← `(tactic| exact fixed_good_22))
  | "c43-r1-reset-upper" => evalTactic (← `(tactic| exact fixed_good_23))
  | "c43-r1-edge[head" => evalTactic (← `(tactic| exact fixed_good_24))
  | _ => throwError "eh_fixed_good: no stored constructor-prefix certificate"

open Lean Elab Tactic Meta in
elab "eh_fixed_head" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let .lit (.strVal p) := t.appArg! |
    throwError "eh_fixed_head: expected a literal prefix"
  match p with
  | "c43-r1-north[north17[base,ln[e,e:k" => evalTactic (← `(tactic| exact fixed_head_00))
  | "c43-r1-reset-start[e," => evalTactic (← `(tactic| exact fixed_head_01))
  | "c43-r1-reset-start[o," => evalTactic (← `(tactic| exact fixed_head_02))
  | _ => throwError "eh_fixed_head: no stored constructor-head certificate"

/-- `ℓ` begins with a rename-stable stemmed literal, or it is a constructor head followed by one of
the two names the pass renaming rewrites in place. -/
def LStem (ℓ : String) : Prop :=
  (∃ p rest, LftGood p ∧ ℓ = p ++ rest) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1.END.LFT1D" ++ rest)) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1D" ++ rest))

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := Or.inl ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact Or.inl ⟨p, rest ++ x, hp, String.append_assoc ..⟩
  · exact Or.inr (Or.inl ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)
  · exact Or.inr (Or.inr ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)

/-- A head followed by a name that begins with `L` is stemmed. -/
theorem stem_L {h : String} (hp : Pre (h ++ "L")) (x rest : String) :
    Stem (h ++ ("L" ++ x ++ rest)) := by
  have := (Stem.lit hp).append (x ++ rest)
  simpa only [String.append_assoc] using this

theorem LStem.stem {ℓ : String} (h : LStem ℓ) : Stem ℓ := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact (Stem.lit hp.1).append rest
  · have e : ("LFT1.END.LFT1D" : String) = "L" ++ "FT1.END.LFT1D" := by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp
    rw [e]
    exact stem_L hh.1 _ _
  · have e : ("LFT1D" : String) = "L" ++ "FT1D" := by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp
    rw [e]
    exact stem_L hh.1 _ _

open Lean Elab Tactic in
/-- Succeeds exactly when the main goal is a predicate applied to a string literal. -/
elab "eh_lit_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isApp do throwError "eh_lit_goal: not an application"
  match t.appArg! with
  | .lit (.strVal _) => pure ()
  | _ => throwError "eh_lit_goal: the argument is not a string literal"

/-- `LftGood` of a concatenation of literals. -/
macro "eh_lgood_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); eh_lit_goal; first
      | eh_fixed_good
      | exact ⟨by eh_stem_lit, by eh_no_start, by eh_no_start⟩))

/-- `LHead` of a literal head. -/
macro "eh_lhead_tac" : tactic =>
  `(tactic| (eh_lit_goal; first
      | eh_fixed_head
      | exact ⟨by eh_pre_tac, by eh_no_start, by eh_no_start⟩))

/-- The state name after a constructor head: one of the three alternatives of `LStem`. -/
theorem lft_state_lstem (h : String) (hh : LHead h) (s : State) :
    LStem (h ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  obtain ⟨hp, h1, h2⟩ := hh
  have good : ∀ x y : String, NoStartIn ("L" ++ x) "LFT1.END.LFT1D" →
      NoStartIn ("L" ++ x) "LFT1D" → LStem (h ++ ("L" ++ x ++ y)) := by
    intro x y hx1 hx2
    refine Or.inl ⟨h ++ ("L" ++ x), y, ⟨?_, noStartIn_append h1 hx1, noStartIn_append h2 hx2⟩,
      by simp only [String.append_assoc]⟩
    rw [← String.append_assoc]
    exact Pre.append hp x
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = m
  cases m with
  | q c =>
    have e : ("LFT1.q" : String) = "L" ++ "FT1.q" := by
        first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp)
        (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp)
  | header =>
    have e : ("LFT1.H" : String) = "L" ++ "FT1.H" ++ "" := by
        first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp)
        (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp)
  | final key =>
    cases key with
    | D =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      exact Or.inr (Or.inl ⟨h, "", ⟨hp, h1, h2⟩, by
        rw [show ("LFT1.END." ++ "LFT1D" : String) = "LFT1.END.LFT1D" ++
            "" by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp]⟩)
    | T =>
      have e : ("LFT1.END." ++ "LFT1T" : String) = "L" ++ "FT1.END.LFT1T" ++ "" := by
          first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by first | (eh_no_start; done) | (simp only
                                                          [String.reduceAppend]; done) | simp)
          (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp)
    | dormantBad =>
      have e : ("LFT1.END." ++ "dormant-bad" : String) =
          "L" ++ "FT1.END.dormant-bad" ++ "" := by
              first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by first | (eh_no_start; done) | (simp only
                                                          [String.reduceAppend]; done) | simp)
          (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp)

/-- A constructor head followed by the key `LFT1D`. -/
theorem lft_keyD_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1D") :=
  Or.inr (Or.inr ⟨h, "", hh, by simp⟩)

/-- A constructor head followed by the key `LFT1T`. -/
theorem lft_keyT_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1T") := by
  obtain ⟨hp, h1, h2⟩ := hh
  have e : ("LFT1T" : String) = "L" ++ "FT1T" := by
      first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp
  refine Or.inl ⟨h ++ "LFT1T", "", ⟨?_, noStartIn_append h1
      (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp),
    noStartIn_append h2 (by
        first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp)⟩, by simp⟩
  rw [e, ← String.append_assoc]
  exact Pre.append hp _

/- Peel a folded LIFT_1 spelling: a rename-stable literal head, or a constructor literal head
followed by a state name. -/
open Lean Elab Tactic Meta in
/-- Recognize an actual append node without unfolding a symbolic controller. -/
elab "eh_append_goal" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let a := t.appArg!
  unless a.isAppOfArity ``HAppend.hAppend 6 || a.isAppOfArity ``String.append 2 do
    throwError "eh_append_goal: expected a syntactic String append"

open Lean Elab Tactic Meta in
/-- Only the explicit source-name application may use the state-name lemma. -/
elab "eh_lft_state_tac" : tactic => withMainContext do
  evalTactic (← `(tactic| eh_append_goal))
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let a := t.appArg!
  unless a.appArg!.isAppOfArity ``Tile.Construction.Passes.Lift.Lft1Control.sourceStateName 1 do
    throwError "eh_lft_state_tac: the right argument is not an opaque LFT source name"
  let args := a.getAppArgs
  let .lit (.strVal h) := args[args.size - 2]! |
    throwError "eh_lft_state_tac: the constructor head is not a literal"
  evalTactic (← `(tactic| apply lft_state_lstem $(quote h); eh_lhead_tac))

open Lean Elab Tactic Meta in
/-- Use only the separating part of a literal; the remaining spelling is a suffix. -/
elab "eh_lstem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let .lit (.strVal s) := t.appArg! |
    throwError "eh_lstem_lit: expected a literal spelling"
  let target := "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]"
  let some n := (s.toList.zip target.toList).toArray.findIdx? (fun cd => cd.1 != cd.2) |
    throwError "eh_lstem_lit: no distinguishing character before the literal ends"
  let p := String.ofList (s.toList.take (n + 1))
  let rest := String.ofList (s.toList.drop (n + 1))
  evalTactic (← `(tactic|
    exact (LStem.lit (show LftGood $(quote p) from by
      eh_lgood_tac)).append $(quote rest)))

macro "eh_np_lstem_tac" : tactic =>
  `(tactic| repeat (first
      | eh_lstem_lit
      | (eh_append_goal; apply LStem.append; eh_lstem_lit)
      | eh_lft_state_tac
      | (eh_append_goal; apply LStem.append)))

/-- Fold the literal pieces (the state names stay opaque) and peel. -/
macro "eh_lft_fold" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, ← String.append_assoc,
      String.reduceAppend]); eh_np_lstem_tac))

/-- **Copy spelling keeps the stem.**  The two LFT1 renamings cannot touch a good literal or
a constructor head, they write `LFT.<n>` / `LFT<n>` after a constructor head, and the mode suffix
only appends. -/
theorem copySpell_stem (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {ℓ : String} (h : LStem ℓ) : Stem (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        ℓ) := by
  have hname : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass,
      ∃ r, Tile.Construction.Passes.Lift.CopyFamily.passName j = "L" ++ r ∧
          NoStartIn ("L" ++ r) "LFT1D" := by
    intro j
    refine ⟨"FT." ++ toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j), ?_, ?_⟩
    · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
      rw [← String.append_assoc, show ("L" ++ "FT." : String) =
          "LFT." by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp]
    · fin_cases j
      · change NoStartIn "LFT.2" "LFT1D"
        eh_no_start
      · change NoStartIn "LFT.3" "LFT1D"
        eh_no_start
  have hkey : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass, ∃ r,
      Tile.Construction.Passes.Lift.CopyFamily.passKey j = "L" ++ r := by
    intro j
    refine ⟨"FT" ++ toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j), ?_⟩
    unfold Tile.Construction.Passes.Lift.CopyFamily.passKey
    rw [← String.append_assoc, show ("L" ++ "FT" : String) =
        "LFT" by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp]
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
  rcases h with ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ | ⟨h, rest, ⟨hp, h1, h2⟩, rfl⟩ |
    ⟨h, rest, ⟨hp, h1, h2⟩, rfl⟩
  · obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp) h1
    obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey
        j) (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp) h2
    rw [ht1, ht2]
    exact (((Stem.lit hs).append _).append _).append _
  · obtain ⟨r, hr, hn⟩ := hname j
    obtain ⟨t1, ht1⟩ := replace_hit h rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp) h1
    rw [ht1, hr, ← @String.append_assoc h ("L" ++ r) t1]
    obtain ⟨t2, ht2⟩ := replace_keep (h ++ ("L" ++ r)) t1 "LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passKey j)
          (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp)
          (noStartIn_append h2 hn)
    rw [ht2]
    have hst : Stem (h ++ ("L" ++ r)) := by
      rw [← String.append_assoc]
      exact (Stem.lit hp).append r
    exact ((hst.append _).append _).append _
  · have hk : NoStartIn (h ++ "LFT1D") "LFT1.END.LFT1D" :=
      noStartIn_append h1 (by first | (eh_no_start; done) | (simp only
                                                              [String.reduceAppend]; done) | simp)
    obtain ⟨t1, ht1⟩ := replace_keep (h ++ "LFT1D") rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp) hk
    rw [← String.append_assoc, ht1, @String.append_assoc h "LFT1D" t1]
    obtain ⟨t2, ht2⟩ := replace_hit h t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey
        j) (by first | (eh_no_start; done) | (simp only [String.reduceAppend]; done) | simp) h2
    obtain ⟨r, hr⟩ := hkey j
    rw [ht2, hr]
    have hst : Stem (h ++ ("L" ++ r ++ t2)) := stem_L hp _ _
    exact (hst.append _).append _

/-! ## LIFT_1 source labels -/

/-- Every LIFT_1 north17 station port: parity, then (at either parity) the state name. -/
theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g with
  | ln p s n =>
    cases p
    · dsimp only [northPortSpell, northBase,
        Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
      have hs : LStem ("c43-r1-north[north17[base,ln[e,e:k" ++
          Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) :=
        lft_state_lstem "c43-r1-north[north17[base,ln[e,e:k" fixed_head_00 s
      simpa only [← String.append_assoc, String.reduceAppend] using
        ((((hs.append ",").append (toString n.val)).append "]").append "]]")
    · dsimp only [northPortSpell, northBase,
        Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
      eh_lft_fold
  | lo p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    cases p <;>
      (dsimp only
          [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
          paritySpell]
       eh_lft_fold)
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
       eh_lft_fold)

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; eh_lft_fold)

/-- The station reset start: the token is `LFT1D`, `LFT1T`, `dormant-bad` or
`dormant-<state name>`. -/
theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  cases p
  · dsimp only [resetStartSpell, paritySpell]
    eh_lft_fold
  · dsimp only [resetStartSpell, paritySpell]
    simp only [← String.append_assoc, String.reduceAppend]
    apply LStem.append
    dsimp only [resetTokenSpell]
    split
    · apply lft_keyD_lstem
      eh_lhead_tac
    · apply lft_keyT_lstem
      eh_lhead_tac
    · eh_lft_fold
    · eh_lft_fold

theorem resetStart_lstem (p : Parity) (k : RouteKey) : LStem (resetStart p k) := by
  cases p
  · dsimp only [resetStart, paritySpell]
    eh_lft_fold
  · dsimp only [resetStart, paritySpell]
    simp only [← String.append_assoc, String.reduceAppend]
    apply LStem.append
    cases k
    · apply lft_keyD_lstem
      eh_lhead_tac
    · apply lft_keyT_lstem
      eh_lhead_tac

/-- A keyed route label is rename-stable as soon as its `c43-r1-<family>` head is. -/
theorem routeLabel_lstem (k : RouteKey) (family : String) (fields : List String)
    (h : LftGood ("c43-r1-" ++ family)) : LStem (routeLabel k family fields) := by
  change LStem ((((("c43-r1-" ++ family) ++ "[" ++
    String.intercalate "," fields) ++ "]") ++ "#") ++ routeKeyName k)
  exact (((((LStem.lit h).append "[").append (String.intercalate "," fields)).append
    "]").append "#").append (routeKeyName k)

/-- A keyed route label of the family `edge`: rename-stable at its first field. -/
theorem routeLabel_lstem1 (k : RouteKey) (family f0 : String) (fields : List String)
    (h : LftGood ("c43-r1-" ++ family ++ "[" ++ f0)) :
    LStem (routeLabel k family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  change LStem ((((("c43-r1-" ++ family) ++ "[" ++
    String.intercalate "," (f0 :: fields)) ++ "]") ++ "#") ++ routeKeyName k)
  rw [hr]
  simpa only [String.append_assoc] using
    ((((LStem.lit h).append r).append "]").append "#").append (routeKeyName k)

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (tailEdge p k i) := by
  apply routeLabel_lstem1
  eh_lgood_tac

theorem tailFork_lstem (p : Parity) (k : RouteKey) : LStem (tailFork p k) := by
  apply routeLabel_lstem
  eh_lgood_tac

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    LStem (lowerStart p k first) := by
  apply routeLabel_lstem
  eh_lgood_tac

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    LStem (lowerEdge p k first i) := by
  apply routeLabel_lstem1
  eh_lgood_tac

theorem westIn_lstem (p : Parity) (k : RouteKey) : LStem (westIn p k) := by
  apply routeLabel_lstem
  eh_lgood_tac

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (westEdge p k i) := by
  apply routeLabel_lstem1
  eh_lgood_tac

theorem westArrive_lstem (p : Parity) (k : RouteKey) : LStem (westArrive p k) := by
  apply routeLabel_lstem
  eh_lgood_tac

theorem upperStart_lstem (p : Parity) (k : RouteKey) : LStem (upperStart p k) := by
  apply routeLabel_lstem
  eh_lgood_tac

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (headEdge p k i) := by
  apply routeLabel_lstem1
  eh_lgood_tac

/-- The LIFT_1 receiver launch `lo[<parity>,<parity>:kLFT.2,3]`. -/
theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    LStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
  generalize p.flip = q
  cases q <;> (dsimp only [paritySpell]; eh_lft_fold)

theorem shearLabel_lstem (g : String) (k : Nat) : LStem (shearLabel g k) := by
  dsimp only [shearLabel]
  eh_lft_fold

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
macro "eh_np_north2_tac" : tactic =>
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
      | eh_np_north2_tac
      | (intro i _; eh_np_north2_tac)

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
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; eh_np_north2_tac,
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
        allIn_cons.mpr ⟨by simp only [returnBridge]; eh_np_north2_tac, allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by eh_np_north2_tac)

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
  · generalize p.flip = q
    cases q <;> (dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell,
                    paritySpell]; eh_fold_stem)
  · simp only [Tile.Construction.Travel.TrvRoute.trvLaunch]
    exact FTrv.trv_lo_stem _ _ _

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

end FLft

end Tile.Construction.Head.EvenFExclusion

#print axioms Tile.Construction.Head.EvenFExclusion.FLft.copySpell_stem
#print axioms Tile.Construction.Head.EvenFExclusion.FLft.lft_stem

