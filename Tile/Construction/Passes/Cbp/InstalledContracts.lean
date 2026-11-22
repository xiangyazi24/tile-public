/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.ClosureCheck
public import Tile.Construction.Passes.Cbp.SelectTakes
public import Tile.Construction.Passes.Cbp.HeaderTargets

@[expose] public section


/-! The installed CBP contracts C2 (header facts), C5 and C6, proved directly
on the installed option arrays. They replace the raw-compiler quotient
`Tile.Construction.Passes.Cbp.RawCbp.QuotientCorrespondence` everywhere it was consumed: no raw
machine, quotient map or state list is used. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.InstalledContracts
open Tile.Construction.Platform.StaticContracts

/-- C2's installed header facts used by the M1/M2 reverse sequence: no
installed option targets a header index, and an installed path from a header
that ends at a header index is empty and ends at that header. -/
def InstalledHeaderFacts : Prop :=
  (∀ (side : Fin 4) (odd : Bool) (state : Nat) (read written : Bool) (next : Nat),
    InstalledCbp.Edge side odd state read written next → 4 ≤ next) ∧
  (∀ (side : Fin 4) (odd : Bool) (header : InstalledCbp.Header) (finish : Nat)
    (input output : List Bool),
    InstalledCbp.Path side odd header.index input output finish → finish < 4 →
      input = [] ∧ output = [] ∧ finish = header.index)

theorem installedHeaderFacts : InstalledHeaderFacts :=
  ⟨fun side odd _ _ _ _ edge => Tile.Construction.Passes.Cbp.HeaderTargets.edge_target side odd
      edge,
    fun side odd header _ _ _ path low =>
      Tile.Construction.Passes.Cbp.HeaderTargets.header_protected side odd header path low⟩

/-- **C5** on all sides and parities, without the raw quotient. -/
theorem headerClosures : InstalledCbp.HeaderClosures :=
  Tile.Construction.Passes.Cbp.InstalledClosure.headerClosures_of
      Tile.Construction.Passes.Cbp.ClosureCheck.nonSelectTakeFree
    Tile.Construction.Passes.Cbp.SelectTakes.selectTakesReachable

/-- **C6** on all sides and parities, without the raw quotient. -/
theorem residueAbsorption : InstalledCbp.ResidueAbsorption :=
  Tile.Construction.Passes.Cbp.InstalledClosure.residueAbsorption_of
      Tile.Construction.Passes.Cbp.ClosureCheck.residuePostAbsorbed
    Tile.Construction.Passes.Cbp.Keys.liveKeyTables

end Tile.Construction.Passes.Cbp.InstalledContracts

#print axioms Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
#print axioms Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures
#print axioms Tile.Construction.Passes.Cbp.InstalledContracts.residueAbsorption
#check @Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
#check @Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures
#check @Tile.Construction.Passes.Cbp.InstalledContracts.residueAbsorption
