/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5LabelOwnershipCore
public import Mathlib.Tactic.DeriveFintype

@[expose] public section


/-!
# Source-primary CBP keyed-return supplement

The constructors are `cbp_stock.keyed_route`, `seam.continue_tail`, and
`c43_r1_restart_concrete`'s tail/lower/west/head paths. Translation and repeated
stations do not affect tile types. The first tail cell is deliberately absent:
`gen_round5_bf_lean.py` exports it among the station extras. Its edge zero thus
has only the incoming occurrence here. Indices below are path positions.
-/
set_option autoImplicit false
namespace Tile.Section4.U4.FamilySelectKeyedRouteStructural
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

abbrev xp : Direction 3 := ⟨0, .positive⟩
abbrev xm : Direction 3 := ⟨0, .negative⟩
abbrev yp : Direction 3 := ⟨1, .positive⟩
abbrev ym : Direction 3 := ⟨1, .negative⟩
abbrev zp : Direction 3 := ⟨2, .positive⟩
abbrev zm : Direction 3 := ⟨2, .negative⟩

set_option backward.isDefEq.respectTransparency false in
/-- The four live consumer keys in `cbp_stock.LIVE_KEYS`. -/
inductive Key | align | pace | fup | bterm
  deriving DecidableEq, Fintype
set_option backward.isDefEq.respectTransparency false in
/-- Lower return geometry differs at the last station. -/
inductive Phase | first | middle
  deriving DecidableEq, Fintype
/-- Source cells after deleting precisely the already installed tail cell zero. -/
inductive Role
  | tailRest (i : Fin 12) | tailFork
  | lower (phase : Phase) (i : Fin 47)
  | west (i : Fin 30) | middleFork | head (i : Fin 51)
  deriving DecidableEq, Fintype
/-- Parity and key affect spelling; role determines geometry. -/
structure Index where
  parity : Bool
  key : Key
  role : Role
  deriving DecidableEq, Fintype
/-- Source edge names and fork/consumer interfaces; no reset-start port remains. -/
inductive Port
  | tailEdge (i : Fin 12) | tailFork | resetLower (phase : Phase)
  | lowerEdge (phase : Phase) (i : Fin 46)
  | resetWestIn | westEdge (i : Fin 29) | resetArrive | resetUpper
  | headEdge (i : Fin 50) | launch
  deriving DecidableEq, Fintype

/-! Each step function compresses the axis-aligned runs of the Python polyline.
Tail starts at (x,y+2,0), lower at (x,y+8,4), west at (x-2,y+8,5),
and head at (x,y+8,6). No generated stock data participates. -/
/-- Tail's five upward, one eastward and six northward internal steps. -/
def tailStep (i : Fin 12) : Direction 3 :=
  if i.val < 5 then zp else if i.val < 6 then xp else yp
/-- Lower polyline steps, including the distinct first/middle cap detours. -/
def lowerStep (phase : Phase) (i : Fin 46) : Direction 3 :=
  if i.val < 1 then yp else if i.val < 2 then xm else if i.val < 7 then zp
  else match phase with
  | .first =>
    if i.val < 16 then yp else if i.val < 24 then zm
    else if i.val < 26 then xp else if i.val < 28 then zm
    else if i.val < 30 then xm else if i.val < 40 then ym else zp
  | .middle =>
    if i.val < 17 then yp else if i.val < 26 then zm
    else if i.val < 27 then xp else if i.val < 28 then zm
    else if i.val < 29 then xm else if i.val < 40 then ym else zp
/-- Head returns to the consumer after the elevated westward detour. -/
def headStep (i : Fin 50) : Direction 3 :=
  if i.val < 2 then xm else if i.val < 7 then zp else if i.val < 23 then yp
  else if i.val < 30 then zm else if i.val < 31 then yp
  else if i.val < 35 then xp else if i.val < 40 then zm
  else if i.val < 42 then xm else if i.val < 49 then ym else zp

/-- Reverse of the preceding edge, or the source's initial interface. -/
def incoming {n : ℕ} (step : Fin n → Direction 3) (edge : Fin n → Port)
    (first : Direction 3 × Port) (i : Fin (n + 1)) : Direction 3 × Port :=
  if h : i.val = 0 then first
  else let e : Fin n := ⟨i.val - 1, by omega⟩
       ((step e).opposite, edge e)
/-- Forward edge or final interface of a source path cell. -/
def outgoing {n : ℕ} (step : Fin n → Direction 3) (edge : Fin n → Port)
    (last : Direction 3 × Port) (i : Fin (n + 1)) : Direction 3 × Port :=
  if h : i.val < n then (step ⟨i.val, h⟩, edge ⟨i.val, h⟩) else last
/-- Two-face serial source constructor; the source paths have distinct faces. -/
def serial (a b : Direction 3 × Port) : PhysicalTile 3 Port :=
  fun d => if d = a.1 then some a.2 else if d = b.1 then some b.2 else none
/-- The exact tail, forks, lower, west, and head face constructors. -/
def sourceFaces : Role → PhysicalTile 3 Port
  | .tailRest i => serial ((tailStep i).opposite, .tailEdge i)
      (outgoing tailStep Port.tailEdge (xm, .tailFork) i.succ)
  | .tailFork => fun d => if d = xp then some .tailFork
      else if d = zm then some (.resetLower .first)
      else if d = zp then some .resetUpper else none
  | .lower ph i => serial (incoming (lowerStep ph) (Port.lowerEdge ph)
      (zp, .resetLower ph) i)
      (outgoing (lowerStep ph) (Port.lowerEdge ph) (xm, .resetWestIn) i)
  | .west i => serial (incoming (fun _ => xm) Port.westEdge (xp, .resetWestIn) i)
      (outgoing (fun _ => xm) Port.westEdge (xm, .resetArrive) i)
  | .middleFork => fun d => if d = xp then some .resetArrive
      else if d = zm then some (.resetLower .middle)
      else if d = zp then some .resetUpper else none
  | .head i => serial (incoming headStep Port.headEdge (zm, .resetUpper) i)
      (outgoing headStep Port.headEdge (zp, .launch) i)

/-- Independent exact port-direction grammar, with the deleted endpoint excluded. -/
def PortFace (d : Direction 3) : Port → Prop
  | .tailEdge i => if i.val = 0 then d = (tailStep i).opposite
      else d = tailStep i ∨ d = (tailStep i).opposite
  | .tailFork => d = xm ∨ d = xp
  | .resetLower _ => d = zm ∨ d = zp
  | .lowerEdge ph i => d = lowerStep ph i ∨ d = (lowerStep ph i).opposite
  | .resetWestIn | .westEdge _ | .resetArrive => d = xm ∨ d = xp
  | .resetUpper => d = zp ∨ d = zm
  | .headEdge i => d = headStep i ∨ d = (headStep i).opposite
  | .launch => d = zp

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Source faces obey the grammar by endpoint provenance, without a stock scan. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | tailRest i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | lower ph i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | west i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace, Direction.opposite, AxisSign.opposite]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | head i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | tailFork | middleFork =>
    simp only [sourceFaces] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]

/-- Every grammar face is realized. Finite cases here are bounded path geometry,
not stock, spelling, or codebook enumeration. -/
theorem portFace_realized (d : Direction 3) (p : Port) (h : PortFace d p) :
    ∃ r : Role, sourceFaces r d = some p := by
  cases p with
  | tailEdge i =>
    by_cases hz : i.val = 0
    · have hd : d = (tailStep i).opposite := by simpa [PortFace, hz] using h
      subst d
      exact ⟨.tailRest i, by simp [sourceFaces, serial]⟩
    · obtain hd | hd := (show d = tailStep i ∨ d = (tailStep i).opposite from
        by simpa [PortFace, hz] using h)
      · subst d
        refine ⟨.tailRest ⟨i.val - 1, by omega⟩, ?_⟩
        fin_cases i <;> simp_all [sourceFaces, outgoing, serial, tailStep,
          Direction.opposite, AxisSign.opposite, xp, xm, yp, ym, zp, zm]
      · subst d
        exact ⟨.tailRest i, by simp [sourceFaces, serial]⟩
  | tailFork =>
    obtain rfl | rfl := h
    · exact ⟨.tailRest 11, rfl⟩
    · exact ⟨.tailFork, rfl⟩
  | resetLower ph =>
    obtain rfl | rfl := h
    · cases ph
      · exact ⟨.tailFork, rfl⟩
      · exact ⟨.middleFork, rfl⟩
    · exact ⟨.lower ph 0, rfl⟩
  | lowerEdge ph i =>
    obtain rfl | rfl := h
    · refine ⟨.lower ph i.castSucc, ?_⟩
      cases ph <;> fin_cases i <;>
        simp [sourceFaces, serial, incoming, outgoing, lowerStep,
          Direction.opposite, AxisSign.opposite, xp, xm, yp, ym, zp, zm]
    · refine ⟨.lower ph i.succ, ?_⟩
      simp [sourceFaces, serial, incoming]
  | resetWestIn =>
    obtain rfl | rfl := h
    · exact ⟨.lower .first 46, rfl⟩
    · exact ⟨.west 0, rfl⟩
  | westEdge i =>
    obtain rfl | rfl := h
    · refine ⟨.west i.castSucc, ?_⟩
      fin_cases i <;> rfl
    · refine ⟨.west i.succ, ?_⟩
      simp [sourceFaces, serial, incoming, Direction.opposite, AxisSign.opposite]
  | resetArrive =>
    obtain rfl | rfl := h
    · exact ⟨.west 29, rfl⟩
    · exact ⟨.middleFork, rfl⟩
  | resetUpper =>
    obtain rfl | rfl := h
    · exact ⟨.tailFork, rfl⟩
    · exact ⟨.head 0, rfl⟩
  | headEdge i =>
    obtain rfl | rfl := h
    · refine ⟨.head i.castSucc, ?_⟩
      fin_cases i <;> simp [sourceFaces, serial, incoming, outgoing, headStep,
        Direction.opposite, AxisSign.opposite, xp, xm, yp, ym, zp, zm]
    · refine ⟨.head i.succ, ?_⟩
      simp [sourceFaces, serial, incoming]
  | launch =>
    have hd : d = zp := h
    subst d
    exact ⟨.head 50, rfl⟩

/-- The Python parity convention. -/
def parityName (b : Bool) : String := if b then "o" else "e"
def keyName : Key → String
  | .align => "ALIGN" | .pace => "PACE" | .fup => "FUP" | .bterm => "bterm"
def phaseName : Phase → String | .first => "first" | .middle => "middle"
/-- Source stems before the key suffix and family prefix are applied. -/
def stem (parity : Bool) : Port → String
  | .tailEdge i => s!"edge[tail,{parityName parity},{i.val}]"
  | .tailFork => s!"reset-tail-fork[{parityName parity}]"
  | .resetLower ph => s!"reset-lower[{parityName parity},{phaseName ph}]"
  | .lowerEdge ph i => s!"edge[lower,{parityName parity},{phaseName ph},{i.val}]"
  | .resetWestIn => s!"reset-west-in[{parityName parity}]"
  | .westEdge i => s!"edge[west,{parityName parity},{i.val}]"
  | .resetArrive => s!"reset-arrive[{parityName parity}]"
  | .resetUpper => s!"reset-upper[{parityName parity}]"
  | .headEdge i => s!"edge[head,{parityName parity},{i.val}]"
  | .launch => ""
/-- Final launch override occurs after tagging, and retains the consumer namespace. -/
def launchSpell (side : Fin 4) (parity : Bool) (key : Key) : String :=
  let q := parityName (!parity)
  let state := match key with
    | .align => "H.al" | .pace => "H.pa" | .fup => "FUP.1" | .bterm => "LFT1.H"
  let nsPrefix := match key with
    | .align | .pace => s!"BF{side.val}:"
    | .fup => s!"FUP{side.val}:"
    | .bterm => ""
  s!"c43-r1-{nsPrefix}north[north17[base,lo[{q},{q}:k{state},3]]]"
/-- Direct `rlab`, key tagging, launch override and `PF.relabel` spelling. -/
def spell (side : Fin 4) (parity : Bool) (key : Key) : Port → String
  | .launch => launchSpell side parity key
  | p => s!"c43-r1-BF{side.val}:{stem parity p}#{keyName key}"
/-- Source constructor spelled before the outer CBP frame action. -/
def sourceTile (side : Fin 4) (i : Index) : PhysicalTile 3 String :=
  fun d => (sourceFaces i.role d).map (spell side i.parity i.key)
/-- Supplement family indexed only by source parity, live key and path role. -/
def stringFamily (side : Fin 4) : Family String where
  Index := Index
  gen := sourceTile side
/-- Independent face-sensitive string grammar. -/
def baseAllows (side : Fin 4) (d : Direction 3) (s : String) : Prop :=
  ∃ parity key p, PortFace d p ∧ spell side parity key p = s
/-- All source-family faces satisfy the direct grammar. -/
theorem stringFamily_faceLabelsIn (side : Fin 4) :
    (stringFamily side).FaceLabelsIn (baseAllows side) := by
  intro i d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.parity, i.key, p, sourceFaces_portFace i.role d p hp, hs⟩

#print axioms sourceFaces_portFace
#print axioms portFace_realized
#print axioms stringFamily_faceLabelsIn
end Tile.Section4.U4.FamilySelectKeyedRouteStructural
