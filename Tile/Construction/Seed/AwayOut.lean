/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.StaticFacts
public import Tile.Construction.Select.RowGeom
public import Tile.Construction.Native.ClaimFactsS4
public import Tile.Construction.Passes.Fan.J
public import Tile.Construction.Chain.Footprint
import all Tile.Construction.Race.Generated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Seed.AwayOut

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Cell)
open Tile.Construction.Chain.RetentionHome (Lz hz Leg vec place)
open Tile.Construction.Chain.RetentionCommit (at_)
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Seed.MacroSeedCensus (rho)
open Tile.Construction.Model.ServiceInstallLayout (slice)
open Tile.Construction.Select.Sites (rotQ rotQn)
open Tile.Construction.Select.RowGeom (rowPt)
open Tile.Construction.Chain.Footprint
  (ChainLeg kindBox stdBox dlyBox chain0 chain1 chain3 chainLegs
    T1 T31 T32 T33 yF)

universe u

/-! The geometric part of the existing native seed classifier. -/

/-! Two scalar block-displacement lemmas. -/

/-! SELECT: a genuine unwrapped endpoint and the 129-cell margin. -/

/-! OUT: the enlarged cube plus outgoing-half inequalities. -/

def OutEnvelope (n : ℕ) (w : Pt) : Prop :=
  -(Tile.Construction.Model.Repr.halfScale n + 122) ≤ w.1 ∧
    w.1 ≤ Tile.Construction.Model.Repr.halfScale n + 122 ∧
    -(Tile.Construction.Model.Repr.halfScale n + 122) ≤ w.2.1 ∧
    w.2.1 ≤ Tile.Construction.Model.Repr.halfScale n + 122 ∧
    -1 ≤ w.2.2 ∧ w.2.2 ≤ 102 ∧
    (w.1 ≤ -Tile.Construction.Model.Repr.halfScale n + 124 → w.2.1 ≤ -16) ∧
    (Tile.Construction.Model.Repr.halfScale n - 124 ≤ w.1 → 16 ≤ w.2.1) ∧
    (w.2.1 ≤ -Tile.Construction.Model.Repr.halfScale n + 124 → 16 ≤ w.1) ∧
    (Tile.Construction.Model.Repr.halfScale n - 124 ≤ w.2.1 → w.1 ≤ -16)

macro "q22415_leg_envelope " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := Tile.Construction.Chain.Footprint.params $n
  have hD := Tile.Construction.Chain.Footprint.dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  fin_cases side <;>
    simp [OutEnvelope, kindBox, stdBox, dlyBox, Leg.place,
      rot, rot1, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px, hH]
      at hlo hhi hu ⊢ <;> omega))

/-! The arithmetic exclusion for OUT, independent of seed words and masks. -/

/-! Applying the geometry to any seed satisfying the classifier. -/

/-! Native-seed endpoint integration: no additional spatial assumption. -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))

local notation "n" => code.tiles.length
local notation "Y₀" => Tile.Construction.Seed.StaticFacts.Y₀ code hseed

end Native

end Tile.Construction.Seed.AwayOut