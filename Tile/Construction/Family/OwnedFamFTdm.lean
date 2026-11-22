/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamFTrv

/-!
# Family `f` against the odd Q6SER heads: the TDM component

Every nonblank face label of every physical tile of
`Tile.Construction.Passes.Tdm.PassFamily.componentFamily` (stations with their north17 and
outer-shear bridges, the 63-tile guide, the decision fork, and the sheared keyed return route) is
`Tile.Construction.Family.OwnedFamF.Stem`.

The tile and list layers are those of `Tile.Construction.Family.AlphabetPresenter.NP.FLCTdm`.  The
label layer is finer: a station label is `north17[base,<family>[<parity>,<parity>:kTDM.…` and
separates at the parity `e` or at the root `T` of the pass name (`FTrv.tdm_baseLab_stem`); bridge,
guide and reset labels likewise; the keyed route labels separate at the family or at the first field
of `c43-r1-edge[…`.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false


namespace Tile.Construction.Family.OwnedFamF.FTdm

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-! ## Label constructors -/

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := FTrv.tdm_lo_stem _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdm.North.sa j μ p b) := by
  exact FTrv.tdm_localLab_stem _ _ _ _ _ 
    (by
      exact Pre.north (w := "sa")
        (List.Mem.tail _
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.head _)
                    )
                  )
                )
              )
            )
          )
        )
        .even) 
    (by
      exact Pre.north (w := "sa")
        (List.Mem.tail _
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.head _)
                    )
                  )
                )
              )
            )
          )
        )
        .travel)

/-- Unfolded TDM spelling with a decided parity: substitute the pass-name root, fold, peel. -/
macro "tdm_fold" ht:ident : tactic =>
  `(tactic| (simp only [Tile.Construction.Passes.Tdm.Core.parityName, $ht:ident, Bool.false_eq_true,
      ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]; np_stem_tac))

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : Stem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) := by
  obtain ⟨t, ht⟩ := FTrv.tdm_passName_root j
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.North.transitionFields, String.intercalate_cons_cons,
      String.intercalate_singleton, Tile.Construction.Passes.Tdm.North.stateName]
     tdm_fold ht)

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  obtain ⟨t, ht⟩ := FTrv.tdm_passName_root j
  cases g <;> cases p <;> (dsimp only [guidePortSpell]; tdm_fold ht)

/-- The shear label `c43-r1-shear[tdm,…` begins with the stem `c43-r1-shear[` of `fRest`. -/
theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  have e : ("c43-r1-shear[tdm," : String) = "c43-r1-shear[" ++ "tdm," := by decide
  have hm : List.Mem "c43-r1-shear[" fRest := by
    unfold fRest
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
  have hs : Stem "c43-r1-shear[" := ⟨_, "", fRest_sep _ hm, String.append_empty.symm⟩
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  rw [e]
  exact ((((hs.append _).append _).append _).append _).append _

/-- A keyed route label `c43-r1-<family>[…]#TDMj~μ` has a stem as soon as `c43-r1-<family>`
does. -/
theorem routeLabel_stem (j : Pass) (μ : Mode) (family : String)
    (fields : List String) (hf : Pre ("c43-r1-" ++ family)) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.routeLabel
      Tile.Construction.Passes.Tdm.RouteFamily.keyed
  apply modeSpell_stem
  exact ((((Stem.lit hf).append _).append _).append _).append _ |>.append _

/-- A keyed route label of the family `edge` stems at its first field. -/
theorem routeLabel_stem1 (j : Pass) (μ : Mode) (family f0 : String)
    (fields : List String) (hf : Pre ("c43-r1-" ++ family ++ "[" ++ f0)) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  unfold Tile.Construction.Passes.Tdm.RouteFamily.routeLabel
      Tile.Construction.Passes.Tdm.RouteFamily.keyed
  apply modeSpell_stem
  rw [hr]
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit hf | apply Stem.append)

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (tailEdge j μ p i) := by
  exact routeLabel_stem1 _ _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[t"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.head _)
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ail")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (tailFork j μ p) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-t"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.head _)
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ail-fork")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerStart_stem (j : Pass) (μ : Mode) (p : Parity) (f : Bool) :
    Stem (lowerStart j μ p f) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-l"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.head _)
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ower")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerEdge_stem (j : Pass) (μ : Mode) (p : Parity) (f : Bool) (i : Nat) :
    Stem (lowerEdge j μ p f i) := by
  exact routeLabel_stem1 _ _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[l"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.head _)
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ower")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westIn_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (westIn j μ p) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-w"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.tail _
                                                                          (List.Mem.head _)
                                                                        )
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "est-in")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (westEdge j μ p i) := by
  exact routeLabel_stem1 _ _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[w"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.head _)
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "est")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westArrive_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (westArrive j μ p) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-a"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.tail _
                                                                          (List.Mem.tail _
                                                                            (List.Mem.head _)
                                                                          )
                                                                        )
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "rrive")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem upperStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (upperStart j μ p) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-u"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.tail _
                                                                          (List.Mem.tail _
                                                                            (List.Mem.tail _
                                                                              (List.Mem.head _)
                                                                            )
                                                                          )
                                                                        )
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "pper")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem headEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (headEdge j μ p i) := by
  exact routeLabel_stem1 _ _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[h"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.head _)
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ead")

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.Core.parityName,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
      Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
     np_stem_tac)

theorem resetStartFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p) := by
  unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.Core.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
     np_stem_tac)

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact FTrv.dly_lo_stem _ _ _ _

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : Stem g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, Stem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n)) (hg : Stem g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

/-! ## Lists of placed tiles -/

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-- Discharge a label-stem goal produced by the station grammar. -/
macro "np_lab_tac" : tactic =>
  `(tactic| with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by pre_tac) (by pre_tac)
    | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by pre_tac) (by pre_tac)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)

/-- Discharge a tile-stem goal built from `tile2`/`tile3`/`withFace`/`if`. -/
macro "np_tile_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | np_lab_tac))

/-- Peel a list of placed tiles. -/
macro "np_moves_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; np_tile_tac)))

/-! ## Station -/

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · np_moves_tac
    · dsimp only; np_tile_tac
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · np_lab_tac
  · split <;> np_lab_tac

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  np_tile_tac

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; np_tile_tac))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  np_tile_tac

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-! ## Guide and fork -/

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · exact resetStartFork_stem _ _ _

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label of a literal family. -/
macro "np_route_lab" : tactic =>
  `(tactic| with_reducible first
    | exact resetStart_stem _ _ _
    | exact nextLaunch_stem _ _ _
    | exact shearSpelling_stem _ _
    | exact tailEdge_stem _ _ _ _
    | exact tailFork_stem _ _ _
    | exact lowerStart_stem _ _ _ _
    | exact lowerEdge_stem _ _ _ _ _
    | exact westIn_stem _ _ _
    | exact westEdge_stem _ _ _ _
    | exact westArrive_stem _ _ _
    | exact upperStart_stem _ _ _
    | exact headEdge_stem _ _ _ _)

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> np_route_lab
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> np_route_lab
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> np_route_lab
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
theorem tdm_stem :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

end Tile.Construction.Family.OwnedFamF.FTdm


#print axioms Tile.Construction.Family.OwnedFamF.FTdm.tdm_stem
