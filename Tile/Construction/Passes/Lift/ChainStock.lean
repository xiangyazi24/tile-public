/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.WorkingReset
public import Tile.Construction.Prefix.Return
public import Tile.Construction.Prefix.SealLN
public import Tile.Construction.FrameZero.String
public import Tile.Construction.Chain.Chain
public import Tile.ATAM.GlueLift
import all Tile.Construction.FrameZero.LabelData
import all Tile.Construction.FrameZero.String
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Data.Repr
import all Init.Prelude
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
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Logic.Function.Basic
import all Init.Data.Cast
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.Core

@[expose] public section

/-!
# Source roles of the CHAIN templates

Source-constructor provenance for the CHAIN templates. Each template is decomposed into the
actual installed working-reset, return and seal grammar (`roles`); every template occurrence is
the tile of its source role, spelled through the pinned label names (`chain_source`). The finite
correspondence checks compare only these eight template lists; they never enumerate the installed
stock. The P5 face checks read the blank and nonblank faces of the CHAIN tiles off these roles;
membership of the roles in the structural base is `Tile.Construction.Chain.SourceMembership`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Chain.Chain (Entry dec)

/-- Semantic constructor provenance for one CHAIN tile. -/
abbrev Role := Tile.Construction.Prefix.WorkingReset.ResetRole ⊕
  (Tile.Construction.Prefix.Return.Role ⊕ Tile.Construction.Prefix.SealLN.Role)

/-- Full physical tile of a source role before framing. -/
def faces : Role → PhysicalTile 3 String
  | .inl r => Tile.Construction.Prefix.WorkingReset.faces r
  | .inr (.inl r) => Tile.Construction.Prefix.Return.faces r
  | .inr (.inr r) => Tile.Construction.Prefix.SealLN.faces r

def resetRoles (p : Tile.Construction.Prefix.Stitch.ResetPhase) : List Role :=
  List.ofFn fun i : Fin (Tile.Construction.Prefix.Stitch.points p).length => .inl (.inl ⟨p, i⟩)

def resetFork (first : Bool) : Role := .inl (.inr first)

def returnRoles {n : ℕ} (f : Fin n → Tile.Construction.Prefix.Return.Role) : List Role :=
  List.ofFn fun i => .inr (.inl (f i))

def sealRoles {n : ℕ} (f : Fin n → Tile.Construction.Prefix.SealLN.Role) : List Role :=
  List.ofFn fun i => .inr (.inr (f i))

/-- The original eight CHAIN pieces, by semantic phase and phase ordinal.
X is an unplaced PROBE launch and is deliberately outside this grammar. -/
def roles : CKind → List Role
  | .P => resetRoles .tail ++ [resetFork true]
  | .F => resetRoles .lowerFirst ++ resetRoles .west ++ [resetFork false]
  | .M => resetRoles .lowerMiddle ++ resetRoles .west ++ [resetFork false]
  | .HE => resetRoles .head ++ returnRoles (.entrance) ++ [.inr (.inl .fork)]
  | .Q => returnRoles (.middle) ++ [.inr (.inl .fork)]
  | .TC => returnRoles (.terminal) ++ sealRoles (.cap) ++ [.inr (.inr .fork)]
  | .W => sealRoles (.west) ++ [.inr (.inr .fork)]
  | .HS => sealRoles (.head)
  | .X => []

/-- Exact whole-tile source provenance of every listed numeric CHAIN
template occurrence, in the original order. Only eight fixed templates are
checked; source membership below is obtained from their constructors. -/
theorem chain_source (k : CKind) (hk : k ≠ .X) :
    (chainTmpl k).map (fun e => GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (dec e).2) =
      (roles k).map faces := by
  cases k <;> first | contradiction | decide +kernel

end Tile.Construction.Passes.Lift.ChainStock
