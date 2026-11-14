/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TOwnForeign

/-! The four private CHAIN namespaces, kept separate from `P5Cls`.
Actual catalogue stem grammars exclude every schema except Z10B, Q6E and F.
The completed-Q6 reset entry and final PROBE launch remain outside this class.
Only literal prefix comparisons are reduced; no source stock is enumerated.
Adapted from the earlier draft's source-only `ChainPrivateHeadsCandidate`. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TChainPrivateClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.OwnedFamGroupA
open Tile.Section4.Round3.OwnedFamGroupB
open Tile.Section4.Round3.OwnedFamRet
open Tile.Section4.Round3.OwnedFamCbp
open Tile.Section4.Round3.P5TOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)

/-- Private internal heads of the actual odd CHAIN, distinct from P5Cls.
The completed-Q6 input and final PROBE launch are deliberately outside it. -/
def chainHeads : List String :=
  ["c43-r1-Q6SER-working-reset[", "c43-r1-Q6SER-periodic-return[",
   "c43-r1-Q6SER-direct-return[", "c43-r1-Q6SEAL-odd["]

abbrev ChainCls (s : String) : Prop := HeadIn chainHeads s

/-! Each comparison is between the existing literal family stems and four heads. -/
private theorem gateStems_sep : ∀ p ∈ gateStems, Sep p chainHeads := by decide
private theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p chainHeads := by decide
private theorem cbpStems_sep : ∀ p ∈ cbpStems, Sep p chainHeads := by decide
private theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p chainHeads := by decide
private theorem fanStems_sep : ∀ p ∈ fanStems, Sep p chainHeads := by decide
private theorem fupStems_sep : ∀ p ∈ fupStems, Sep p chainHeads := by decide
private theorem legStems_sep : ∀ p ∈ legStems, Sep p chainHeads := by decide
private theorem originGateStems_sep : ∀ p ∈ originGateStems, Sep p chainHeads := by decide
private theorem originTagStems_sep : ∀ p ∈ originTagStems, Sep p chainHeads := by decide
private theorem originSealStems_sep : ∀ p ∈ originSealStems, Sep p chainHeads := by decide
private theorem stitchStems_sep : ∀ p ∈ stitchStems, Sep p chainHeads := by decide
private theorem retStems_sep : ∀ p ∈ retStems, Sep p chainHeads := by decide
private theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p chainHeads := by decide
private theorem seedStems_sep : ∀ p ∈ seedStems, Sep p chainHeads := by decide
private theorem drpStems_sep : ∀ p ∈ drpStems, Sep p chainHeads := by decide
private theorem q6dStems_sep : ∀ p ∈ q6dStems, Sep p chainHeads := by decide
private theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p chainHeads := by decide
private theorem seamStems_sep : ∀ p ∈ seamStems, Sep p chainHeads := by decide

/-- Actual installation preserves exclusion because the replacement seam
labels also have prefixes outside the four private CHAIN namespaces. -/
theorem installed_free_of_grammar {P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p chainHeads) :
    Free ChainCls (InstInv.family k) :=
  free_installed_of_grammar hG hsep seamStems_sep

/-- Only these three catalogue schemas remain for the private CHAIN class. -/
def Residual : Inv.Fam → Prop
  | .z10b _ | .q6e _ | .f _ => True
  | _ => False

/-- The other eighteen actual installed schemas, including RACE55, contain no
private CHAIN label. This conclusion includes all frames and side parameters. -/
theorem foreign_installed_free (k : Inv.Fam) (hk : ¬ Residual k) :
    Free ChainCls (InstInv.family k) := by
  cases k with
  | bgate j => exact installed_free_of_grammar (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact installed_free_of_grammar (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact installed_free_of_grammar (cbp_grammar s) cbpStems_sep
  | cdprime j => exact installed_free_of_grammar (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact installed_free_of_grammar (drp_grammar j) drpStems_sep
  | f j => exact (hk trivial).elim
  | fan s => exact installed_free_of_grammar (fan_grammar s) fanStems_sep
  | fup s => exact installed_free_of_grammar (fup_grammar s) fupStems_sep
  | leg j => exact installed_free_of_grammar (leg_grammar j) legStems_sep
  | originGate j => exact installed_free_of_grammar (originGate_grammar j) originGateStems_sep
  | originProbeRace j => exact installed_free_of_grammar (originProbeRace_grammar j) originTagStems_sep
  | originRetCd j => exact installed_free_of_grammar (originRetCd_grammar j) originTagStems_sep
  | originSeal j => exact installed_free_of_grammar (originSeal_grammar j) originSealStems_sep
  | q6d j => exact installed_free_of_grammar (q6d_grammar j) q6dStems_sep
  | q6eStitch j => exact installed_free_of_grammar (q6eStitch_grammar j) stitchStems_sep
  | q6e j => exact (hk trivial).elim
  | race55 j => exact installed_free_of_grammar (race55_grammar j) race55Stems_sep
  | ret j => exact installed_free_of_grammar (ret_grammar j) retStems_sep
  | retSide s j => exact installed_free_of_grammar (retSide_grammar s j) strippedStems_sep
  | seed => exact installed_free_of_grammar seed_grammar seedStems_sep
  | z10b j => exact (hk trivial).elim


/-- Every installed nonresidual family is absent from every private CHAIN label. -/
theorem foreign_absent (k : Inv.Fam) (hk : ¬ Residual k)
    (m : String) (hm : ChainCls m) : P5TOwnPlatform.Absent k m := by
  intro x hx d hd
  exact foreign_installed_free k hk x hx d m hd hm

end Tile.Section4.Round3.P5TChainPrivateClass
#print axioms Tile.Section4.Round3.P5TChainPrivateClass.foreign_installed_free
#print axioms Tile.Section4.Round3.P5TChainPrivateClass.foreign_absent
