/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarCbpClosureCheck
public import Tile.Section4.Round3.R5StarCbpSelectTakes
public import Tile.Section4.Round3.R5StarCbpHeaderTargets

@[expose] public section


/-! The installed CBP contracts C2 (header facts), C5 and C6, proved directly
on the installed option arrays. They replace the raw-compiler quotient
`R5StarRawCbp.QuotientCorrespondence` everywhere it was consumed: no raw
machine, quotient map or state list is used. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarCbpInstalledContracts
open R5StarStaticContracts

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
  ⟨fun side odd _ _ _ _ edge => R5StarCbpHeaderTargets.edge_target side odd edge,
    fun side odd header _ _ _ path low =>
      R5StarCbpHeaderTargets.header_protected side odd header path low⟩

/-- **C5** on all sides and parities, without the raw quotient. -/
theorem headerClosures : InstalledCbp.HeaderClosures :=
  R5StarCbpInstalledClosure.headerClosures_of R5StarCbpClosureCheck.nonSelectTakeFree
    R5StarCbpSelectTakes.selectTakesReachable

/-- **C6** on all sides and parities, without the raw quotient. -/
theorem residueAbsorption : InstalledCbp.ResidueAbsorption :=
  R5StarCbpInstalledClosure.residueAbsorption_of R5StarCbpClosureCheck.residuePostAbsorbed
    R5StarCbpKeys.liveKeyTables

end Tile.Section4.Round3.R5StarCbpInstalledContracts

#print axioms Tile.Section4.Round3.R5StarCbpInstalledContracts.installedHeaderFacts
#print axioms Tile.Section4.Round3.R5StarCbpInstalledContracts.headerClosures
#print axioms Tile.Section4.Round3.R5StarCbpInstalledContracts.residueAbsorption
#check @Tile.Section4.Round3.R5StarCbpInstalledContracts.installedHeaderFacts
#check @Tile.Section4.Round3.R5StarCbpInstalledContracts.headerClosures
#check @Tile.Section4.Round3.R5StarCbpInstalledContracts.residueAbsorption
