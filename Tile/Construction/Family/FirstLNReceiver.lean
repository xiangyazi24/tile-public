/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Labels.PartialCatalog
import Tile.Construction.Family.AlphabetPresenter
import Tile.Construction.Labels.LabelOwnershipR1FrameZero
import Tile.Construction.Prefix.EvenSourceLabels
import Tile.Construction.Family.OwnedFamGroupA
import Tile.Construction.Family.OwnedFamGroupB
import Tile.Construction.Family.OwnedFamRet
import Tile.Construction.Family.OwnedFamCbp
import Tile.Construction.Family.ProbeTailOwnForeign
import Tile.Construction.Family.FReceivingCompat
import Tile.Construction.Passes.Tdm.ComponentOrient
import Tile.Construction.Passes.Lift.LftCopyGrammar
import Tile.Construction.Passes.Delay.DepositRepairInternal
import Tile.Construction.Passes.Delay.DepositCatalogForeign
import Tile.Construction.FrameZero.ApexSeamCatalogProduction

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace in
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Lift.Lift1J.stockG

/- No new caller classification premise; default resource limits unchanged.
   Source pin: ba7fa9091ed7f2c849353e6e69dfb7651a9b6e9b. -/



namespace Tile.Construction.Family.FirstLnFOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm)
open Tile.Construction.Travel.TrvStationOrient (EndsBr)
open Tile.Construction.Travel.TrvLabelDir (NotBr Char7 char7_eq notBr_append)
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq fs_append)
open Tile.Construction.Family.FOrientCore (OrientedBy Safe)
open Tile.Construction.Family.F0TaggedCore (FGlue render)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/- The checked TRAVEL grammar retains output/launch labels. -/

/- This includes all twelve passes and the original final Q6SER launch. -/

/- Original TDM spellings retain their mode suffix and outer shear spelling. -/

/- Classify the face of this supplied actual tile, for a source exclusion. -/

/- Factor the actual DELAY taggedSpell, including the embedded gate tag. -/
theorem delay_suffix (mu : Tile.Construction.Passes.Delay.Control.Mode) (s : String) :
    FrameSafe (s ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) ∧
      NotBr (s ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) := by
  rw [String.append_assoc]
  constructor
  · apply fs_append
    · cases mu <;> decide
    · cases mu <;> decide
  · apply notBr_append
    · cases mu <;> unfold NotBr <;> decide
    · cases mu <;> decide

theorem delay_close_suffix (mu : Tile.Construction.Passes.Delay.Control.Mode) (s : String) :
    FrameSafe (s ++ "]~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) ∧
      NotBr (s ++ "]~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) := by
  have h := delay_suffix mu (s ++ "]")
  cases mu <;>
    simpa [Tile.Construction.Passes.Delay.WestSpelling.modeSpell, String.append_assoc] using h

theorem delay_base_class (a : Tile.Construction.Passes.Delay.Core.Label) :
    (FrameSafe (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 ∧
      NotBr (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) ∨
    ∃ mu q, (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 =
      Tile.Construction.Family.F0DelayTagged.gateBase mu q := by
  cases a with
  | north mu port => exact Or.inl (delay_suffix mu _)
  | guide mu q s port =>
    cases port <;> exact Or.inl (delay_close_suffix mu _)
  | excursion mu q key port =>
    left
    change FrameSafe "UNUSED-EXCURSION-LABEL" ∧ NotBr "UNUSED-EXCURSION-LABEL"
    constructor
    · right; decide
    · unfold NotBr; decide
  | resetStart mu q key => exact Or.inl (delay_close_suffix mu _)
  | west w => exact Or.inl (delay_suffix w.mode _)
  | route mu q key port => exact Or.inl (delay_suffix mu _)
  | gate mu q => exact Or.inr ⟨mu, q, rfl⟩

theorem delay_gate_fs (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    FrameSafe (Tile.Construction.Family.F0DelayTagged.gateBase mu q) := by
  left
  cases mu <;> cases q <;> rfl

theorem delay_base_fs (a : Tile.Construction.Passes.Delay.Core.Label) :
    FrameSafe (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  rcases delay_base_class a with ⟨h, _⟩ | ⟨mu, q, he⟩
  · exact h
  · rw [he]
    exact delay_gate_fs mu q

theorem render_label (g : FGlue) :
    render g = Tile.Construction.Frames.Frozen.label g.2 g.1 := by
  rcases g with ⟨s, j⟩
  fin_cases j <;> simp [render, Tile.Construction.Frames.Frozen.label,
      Tile.Construction.Frames.Frozen.suffix, String.append_assoc]

/- Actual F0/Four generator fold. The conclusion keeps the same t. -/

end Tile.Construction.Family.FirstLnFOwner



namespace Tile.Construction.Family.InitialLnZ10B

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Labels.Inventory
open Tile.Construction.Family.OwnedCore

abbrev LN0Heads : List String :=
  ["c43-r1-north[north17[base,ln[e,e:kLFT1.H,0]]]",
   "c43-r1-north[north17[base,ln[o,o:kLFT1.H,0]]]"]

def LNStem (l : String) : Prop :=
  ∃ p rest, Sep p LN0Heads ∧ l = p ++ rest

theorem LNStem.lit {l : String} (h : Sep l LN0Heads) : LNStem l :=
  ⟨l, "", h, by simp⟩

theorem LNStem.append {l : String} (h : LNStem l) (x : String) :
    LNStem (l ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc⟩

theorem LNStem.outside {l : String} (h : LNStem l) :
    ¬ HeadIn LN0Heads l := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

macro "ln0_z10b_stem_tac" : tactic =>
  `(tactic| repeat
    (first | exact LNStem.lit (by decide) | apply LNStem.append))

namespace Z10B

open Tile.Construction.Family.AlphabetPresenter.Z10BT
  (probe_sourceName_pre)

end Z10B

end Tile.Construction.Family.InitialLnZ10B



namespace Tile.Construction.Family.FirstLNOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm)
open Tile.Construction.Labels.Inventory
open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA
  Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet
      Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drp_grammar q6d_grammar)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

def ln0 (p : Parity) : String :=
  Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
    (.ln p Tile.Construction.Passes.Lift.Lft1Control.initial 0)

def query (j : Fin 4) (p : Parity) : String :=
  Tile.Construction.Frames.Frozen.label j (ln0 p)

end Tile.Construction.Family.FirstLNOwner



namespace Tile.Construction.Family.FirstLNContact

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J
  (GLab LL Ent ents tag tag' relabel spellG spellC recvTile
    readerTileL allShapes mem_stockG_ctx)
open Tile.Construction.Passes.Lift.Lft1Control (initial)
open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell)
open Tile.Construction.Passes.Lift.CopyFamily (identityState)
open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile strTile_eq)
open Tile.Construction.Passes.Lift.LftCopyGrammar
  (unpaint StationFace RecvCopy StationFace_canon StationFace_unpaint
    RouteFace RouteFace_shallow unpaint_route_nonlaunch unpaint_nextLaunch)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

def initialLN (p : Parity) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Lift.Lft1Reader.readerTile p initial false .ln

theorem initialLN_bit (p : Parity) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p initial b .ln = initialLN p := rfl

end Tile.Construction.Family.FirstLNContact


-- Native intake diagnostics; candidate above is preserved byte for byte.
