/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.LabelOwnershipCore
public import Mathlib.Tactic.DeriveFintype

@[expose] public section


/-!
# Source constructors for C′ and D′

The paths and ports transcribe the active `cprime`, `pair.chain`, `pair.stop`
and `fork_faces` of `design-round5/G1-DPRIME/dprime-design.json`, as audited
in the source analysis. Indices are path positions, never generated stock indices. The
independent port grammar includes the shared KONN and gate interfaces.
-/
set_option autoImplicit false
namespace Tile.Construction.Labels.CDprime
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-! Coordinate direction abbreviations; definitionally the standard grid faces. -/
abbrev xp : Direction 3 := ⟨0, .positive⟩
abbrev xm : Direction 3 := ⟨0, .negative⟩
abbrev yp : Direction 3 := ⟨1, .positive⟩
abbrev ym : Direction 3 := ⟨1, .negative⟩
abbrev zp : Direction 3 := ⟨2, .positive⟩
abbrev zm : Direction 3 := ⟨2, .negative⟩

/-- The source calls: C′ path, fork, continuation path and singleton stop. -/
inductive Role where
  | c (i : Fin 13) | fork | cont (i : Fin 35) | stop
  deriving DecidableEq, Fintype

/-- Source edge names and the five shared interfaces. -/
inductive Port where
  | konn | cEdge (i : Fin 12) | dEntry | dCont | dStop
  | contEdge (i : Fin 34) | dGate
  deriving DecidableEq, Fintype

/-- Integer triple in the station-relative frame. -/
def xyz (x y z : ℤ) : Position 3 := ![x, y, z]

/-- C′ coordinates, compressed into the affine segments of the source path. -/
def cPos (i : Fin 13) : Position 3 :=
  if i.val ≤ 4 then xyz (-3) (i.val - 4) (-2)
  else if i.val ≤ 7 then xyz (-3) (i.val - 5) (-1)
  else if i.val ≤ 9 then xyz (-3) (i.val - 6) 0
  else if i.val = 10 then xyz (-2) 3 0
  else if i.val = 11 then xyz (-2) 4 0 else xyz (-1) 4 0

/-- Continuation coordinates; its last cell is in the preceding station. -/
def contPos (i : Fin 35) : Position 3 :=
  if i.val ≤ 31 then xyz (-1 - i.val) 3 (-1)
  else if i.val = 32 then xyz (-32) 4 (-1)
  else if i.val = 33 then xyz (-32) 4 0 else xyz (-33) 4 0

/-- Forward steps at C′ bends, with vertical straight runs elsewhere. -/
def cStep (i : Fin 12) : Direction 3 :=
  if i.val = 4 ∨ i.val = 7 then zp
  else if i.val = 9 ∨ i.val = 11 then xp else yp

/-- The two continuation bends separate the long negative-x runs. -/
def contStep (i : Fin 34) : Direction 3 :=
  if i.val = 31 then yp else if i.val = 32 then zp else xm

/-- The source's tuple argument is preserved literally by Python's spelling. -/
def spell : Port → String
  | .konn => "c43-r1-RET:ret[konn]"
  | .cEdge i => "c43-r1-RET:ret[('C',)," ++ toString i.val ++ "]"
  | .dEntry => "c43-r1-RET:ret[D,entry]"
  | .dCont => "c43-r1-RET:ret[D,cont]"
  | .dStop => "c43-r1-RET:ret[D,stop]"
  | .contEdge i => "c43-r1-RET:ret[('Dcont',)," ++ toString i.val ++ "]"
  | .dGate => "c43-r1-RET:ret[D,gate]"

/-! A serial constructor retains both endpoint interfaces. Its incoming and
outgoing pairs are explicit, so face classification does not enumerate tiles. -/

/-- Incoming face/port at a serial cell, reversing the preceding edge. -/
def incoming {n : ℕ} (step : Fin n → Direction 3) (edge : Fin n → Port)
    (first : Direction 3 × Port) (i : Fin (n + 1)) : Direction 3 × Port :=
  if h : i.val = 0 then first
  else let e : Fin n := ⟨i.val - 1, by omega⟩
       ((step e).opposite, edge e)

/-- Outgoing face/port at a serial cell, or the final interface. -/
def outgoing {n : ℕ} (step : Fin n → Direction 3) (edge : Fin n → Port)
    (last : Direction 3 × Port) (i : Fin (n + 1)) : Direction 3 × Port :=
  if h : i.val < n then (step ⟨i.val, h⟩, edge ⟨i.val, h⟩) else last

/-- A serial cell exposes its incoming and outgoing ports only. -/
def serial (a b : Direction 3 × Port) : PhysicalTile 3 Port :=
  fun d => if d = a.1 then some a.2 else if d = b.1 then some b.2 else none

/-- Exact serial, fork and singleton-stop source face equations. -/
def sourceFaces : Role → PhysicalTile 3 Port
  | .c i => serial (incoming cStep Port.cEdge (xp, .konn) i)
      (outgoing cStep Port.cEdge (ym, .dEntry) i)
  | .cont i => serial (incoming contStep Port.contEdge (zp, .dCont) i)
      (outgoing contStep Port.contEdge (ym, .dEntry) i)
  | .fork => fun d => if d = yp then some .dEntry
      else if d = zm then some .dCont else if d = ym then some .dStop else none
  | .stop => serial (yp, .dStop) (ym, .dGate)

/-- Independent direction grammar by semantic port, not by stock membership. -/
def PortFace (d : Direction 3) : Port → Prop
  | .konn => d = xp
  | .cEdge e => d = cStep e ∨ d = (cStep e).opposite
  | .dEntry => d = yp ∨ d = ym
  | .dCont => d = zm ∨ d = zp
  | .dStop => d = ym ∨ d = yp
  | .contEdge e => d = contStep e ∨ d = (contStep e).opposite
  | .dGate => d = ym

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

/-- A serial cell always displays its incoming port. -/
theorem serial_in (a b : Direction 3 × Port) : serial a b a.1 = some a.2 := by
  simp [serial]

/-- Each C′ internal bond is present on the following cell's reverse face. -/
theorem c_edge_in (i : Fin 12) :
    sourceFaces (.c i.succ) (cStep i).opposite = some (.cEdge i) := by
  have h := serial_in (incoming cStep Port.cEdge (xp, .konn) i.succ)
    (outgoing cStep Port.cEdge (ym, .dEntry) i.succ)
  simpa [sourceFaces, incoming] using h

/-- Each continuation bond has its reverse occurrence. -/
theorem cont_edge_in (i : Fin 34) :
    sourceFaces (.cont i.succ) (contStep i).opposite = some (.contEdge i) := by
  have h := serial_in (incoming contStep Port.contEdge (zp, .dCont) i.succ)
    (outgoing contStep Port.contEdge (ym, .dEntry) i.succ)
  simpa [sourceFaces, incoming] using h

/-- The shared incoming KONN interface is present. -/
theorem c_first : sourceFaces (.c 0) xp = some .konn := rfl
/-- C′ terminates at the fork entry. -/
theorem c_last : sourceFaces (.c 12) ym = some .dEntry := rfl
/-- Continuation starts on the reverse face of the fork continuation output. -/
theorem cont_first : sourceFaces (.cont 0) zp = some .dCont := rfl
/-- The preceding station is reached with the same fork entry port. -/
theorem cont_last : sourceFaces (.cont 34) ym = some .dEntry := rfl
/-- The stop reaches the external gate using the shared gate interface. -/
theorem stop_out : sourceFaces .stop ym = some .dGate := rfl

#print axioms sourceFaces_portFace
end Tile.Construction.Labels.CDprime
