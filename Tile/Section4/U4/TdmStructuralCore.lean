/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Inventory

@[expose] public section


/-!
Source-native control and label equalities for the TDM copy passes.

`design-round4/B/lift.py:301-324,370-383,418-458` makes TDM.1–3
identity-copy drivers. The first tile receives the launch for its pass; the
last route tile emits the launch of the next pass, or DELAY after TDM.3.
The source's serial-path labels are deliberately reused between incident
faces and sometimes between repeated stations. The index of a tile is not a
label. A private label below carries the source's base spelling as a single
field; no bit, occurrence, or tile-role tag is added.

This module does not identify the old `Fin 5260` literal stock with the new
structured family. The remaining station/return/shear generators must supply
the source base spellings and connect these constructors to physical tiles.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.TdmStructuralCore

abbrev Pass := Fin 3
abbrev Mode := Bool
abbrev Parity := Bool

/-- The only shared TDM boundaries: a launch into one of the three passes,
or the exit into DELAY. The first launch is supplied by TRV; a later launch is
supplied by the preceding TDM gate. -/
inductive Wire where
  | launch (receiver : Pass) (mode : Mode) (receiverParity : Parity)
  | delay (mode : Mode) (receiverParity : Parity)
  deriving DecidableEq

/-- Exactly the finite connector labels of the 63-tile guide serial path.
The path has an entrance, 62 interior edges, and a fork connector. -/
inductive GuidePort where
  | entrance
  | edge (k : Fin 62)
  | fork
  deriving DecidableEq

/-- Private source spelling, the structured guide connectors, and explicit
shared boundary wires. The source base spelling already determines which
other path edges have equal glue. -/
inductive Label where
  | internal (pass : Pass) (mode : Mode) (base : String)
  | guide (pass : Pass) (mode : Mode) (parity : Parity) (port : GuidePort)
  | wire (w : Wire)
  deriving DecidableEq

/-- TDM's driver copies its input bit and keeps the same pass state. -/
def copyDelta (pass : Pass) (bit : Bool) : Bool × Pass := (bit, pass)

theorem copyDelta_bit (pass : Pass) (bit : Bool) :
    (copyDelta pass bit).1 = bit := rfl

theorem copyDelta_state (pass : Pass) (bit : Bool) :
    (copyDelta pass bit).2 = pass := rfl

/-- `mode_tile`: blank faces stay blank; a present source face gets one mode
suffix. The gate is handled separately because its launch is restored after
the route is mode-suffixed. -/
def modeSpell (mode : Mode) (base : String) : String :=
  base ++ (if mode then "~T" else "~D")

def modeFace (mode : Mode) (face : Option String) : Option String :=
  face.map (modeSpell mode)

theorem modeFace_blank (mode : Mode) : modeFace mode none = none := rfl

theorem modeFace_present (mode : Mode) (base : String) :
    modeFace mode (some base) = some (modeSpell mode base) := rfl

/-- The source's `keyed_route` suffix precedes the mode suffix on internal
route faces. The first reset-start face and final launch are overrides, so
this constructor is used only for unchanged internal faces. -/
def routePrivateSpell (pass : Pass) (mode : Mode) (base : String) : String :=
  modeSpell mode (base ++ "#TDM" ++ toString (pass.val + 1))

/-- Source state/key and parity renderers for guide labels. The actual guide
edges are `rlab("edge", "guide", pi, "TDM.j", k)` from
`c43_r1_r2_seam.py:313-329` and `c43_r1_restart_concrete.py:128-146`.
The read bit is absent from all three guide labels. -/
def passName (pass : Pass) : String := "TDM." ++ toString (pass.val + 1)
def parityName (parity : Parity) : String := if parity then "o" else "e"

def guideIn (pass : Pass) (mode : Mode) (parity : Parity) : Label :=
  .guide pass mode parity .entrance

def guideEdge (pass : Pass) (mode : Mode) (parity : Parity) (k : Fin 62) : Label :=
  .guide pass mode parity (.edge k)

def guideFork (pass : Pass) (mode : Mode) (parity : Parity) : Label :=
  .guide pass mode parity .fork

/-- Exact source serialization of the guide connector before the mode suffix.
It is used only by the external six-face export; physical equality in Lean is
the structured `GuidePort` equality. -/
def guidePortSpell (pass : Pass) (parity : Parity) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ parityName parity ++ "," ++ passName pass ++ "]"
  | .edge k => "c43-r1-edge[guide," ++ parityName parity ++ "," ++ passName pass ++
      "," ++ toString k.val ++ "]"
  | .fork => "c43-r1-guide-fork[" ++ parityName parity ++ "," ++ passName pass ++ "]"

/-- The 63 interior guide tiles use 62 internal edges. Tile `k` receives
edge `k-1` except at the native entrance, and emits edge `k` except at the
fork. The guide's path geometry is supplied by `TdmStructuralGuideReset`. -/
def guideIncoming (pass : Pass) (mode : Mode) (parity : Parity) (k : Fin 63) : Label :=
  if k.val = 0 then guideIn pass mode parity
  else guideEdge pass mode parity ⟨k.val - 1, by omega⟩

def guideOutgoing (pass : Pass) (mode : Mode) (parity : Parity) (k : Fin 63) : Label :=
  if h : k.val + 1 < 63 then guideEdge pass mode parity ⟨k.val, by omega⟩
  else guideFork pass mode parity

theorem guide_edge_match (pass : Pass) (mode : Mode) (parity : Parity)
    (k : Fin 63) (hk : k.val + 1 < 63) :
    guideOutgoing pass mode parity k =
      guideIncoming pass mode parity ⟨k.val + 1, hk⟩ := by
  simp [guideOutgoing, guideIncoming, hk, Nat.add_sub_cancel_left]

/-- The first LU's `zm`, supplied by TRV or the previous TDM gate. -/
def firstLaunch (pass : Pass) (mode : Mode) (parity : Parity) : Label :=
  Label.wire (.launch pass mode parity)

/-- The gate's `zp`: TDM.1/2 launch the next pass at opposite parity;
TDM.3 launches DELAY. -/
def gateLaunch (pass : Pass) (mode : Mode) (parity : Parity) : Label :=
  if h : pass.val < 2 then
    Label.wire (.launch ⟨pass.val + 1, by omega⟩ mode (!parity))
  else
    Label.wire (.delay mode (!parity))

theorem gate_one_to_two (mode : Mode) (parity : Parity) :
    gateLaunch (⟨0, by decide⟩ : Pass) mode parity =
      firstLaunch (⟨1, by decide⟩ : Pass) mode (!parity) := rfl

theorem gate_two_to_three (mode : Mode) (parity : Parity) :
    gateLaunch (⟨1, by decide⟩ : Pass) mode parity =
      firstLaunch (⟨2, by decide⟩ : Pass) mode (!parity) := rfl

theorem gate_three_to_delay (mode : Mode) (parity : Parity) :
    gateLaunch (⟨2, by decide⟩ : Pass) mode parity =
      Label.wire (.delay mode (!parity)) := rfl

/-- Private-label elimination is a constructor fact; shared launch wires are
not claimed to distinguish a producing pass from a receiving pass. -/
theorem private_eq_private {j k : Pass} {mu nu : Mode} {a b : String}
    (h : Label.internal j mu a = Label.internal k nu b) :
    j = k ∧ mu = nu ∧ a = b := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

end Tile.Section4.U4.TdmStructuralCore
