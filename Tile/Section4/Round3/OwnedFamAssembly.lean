/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedFamGroupA
import Tile.Section4.Round3.OwnedFamRet
import Tile.Section4.Round3.OwnedFamGroupB
import Tile.Section4.Round3.OwnedFamCbp
import Tile.Section4.Round3.OwnedFamNoFork

/-!
# The owned law for a source in the odd Q6SER namespace: family count

`owned_odd_of_parts` is `OwnedCore.owned_of_parts` for ANY source `(S, f, σ, Dom, X)` that
presents only labels of a literal head set on the non-exempt faces of its domain
(`Presents (HeadIn H) f σ Dom X`), with the catalogue families proved free of that namespace
plugged in.  The `Presents` fact of a concrete consumer is not proved here.

* `owned_odd_of_parts` (G2 / odd Q6SER stations, `H = HOdd`): open families 21 → 5
  (`drp`, `f`, `q6d`, `q6e`, `z10b`).  `f` is NOT free of `HOdd`
  (`OwnedFamFCollision.f_old_not_free`): its family fact must use the exemption.
The tail instance is `OwnedFamTail.owned_tail_of_parts`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedFamAssembly

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock
  Tile.Section4.U4.P5SeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.R5ExemptWorld (OwnedX)
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.OwnedFamGroupA
open Tile.Section4.Round3.OwnedFamRet
open Tile.Section4.Round3.OwnedFamGroupB
open Tile.Section4.Round3.OwnedFamCbp
open Tile.Section4.Round3.OwnedFamNoFork

variable {La : Type} [DecidableEq La]

/-! ## 1. G2: the odd Q6SER namespace -/

/-- **The owned law of a source in the odd Q6SER namespace, from the five open families.** -/
theorem owned_odd_of_parts (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop)
    (hP : Presents (HeadIn HOdd) f σ Dom X)
    (hdrp : ∀ j, FamOwned S f σ Dom X (.drp j))
    (hf : ∀ j, FamOwned S f σ Dom X (.f j))
    (hq6d : ∀ j, FamOwned S f σ Dom X (.q6d j))
    (hq6e : ∀ j, FamOwned S f σ Dom X (.q6e j))
    (hz10b : ∀ j, FamOwned S f σ Dom X (.z10b j)) :
    OwnedX S f σ Dom X :=
  owned_of_parts S f σ Dom X
    (fun j => famOwned_of_grammar hP (bgate_grammar j) gate_sep_odd seam_sep_odd)
    (fun s j => famOwned_of_grammar hP (bgateSide_grammar s j) gateSide_sep_odd seam_sep_odd)
    (fun s => famOwned_of_grammar hP (cbp_grammar s) cbp_sep_odd seam_sep_odd)
    (fun j => famOwned_of_grammar hP (cdprime_grammar j) cdprime_sep_odd seam_sep_odd)
    hdrp hf
    (fun s => famOwned_of_grammar hP (fan_grammar s) fan_sep_odd seam_sep_odd)
    (fun s => famOwned_of_grammar hP (fup_grammar s) fup_sep_odd seam_sep_odd)
    (fun j => famOwned_of_grammar hP (leg_grammar j) leg_sep_odd seam_sep_odd)
    (fun j => famOwned_of_grammar hP (originGate_grammar j) originGate_sep_odd seam_sep_odd)
    (fun j => famOwned_of_grammar hP (originProbeRace_grammar j) originTag_sep_odd seam_sep_odd)
    (fun j => famOwned_of_grammar hP (originRetCd_grammar j) originTag_sep_odd seam_sep_odd)
    (fun j => famOwned_of_grammar hP (originSeal_grammar j) originSeal_sep_odd seam_sep_odd)
    hq6d
    (fun j => famOwned_of_grammar hP (q6eStitch_grammar j) stitch_sep_odd seam_sep_odd)
    hq6e
    (fun j => famOwned_of_grammar hP (race55_grammar j) race55_sep_odd seam_sep_odd)
    (fun j => famOwned_of_grammar hP (ret_grammar j) ret_sep_odd seam_sep_odd)
    (fun s j => famOwned_of_grammar hP (retSide_grammar s j) retSide_sep_odd seam_sep_odd)
    (famOwned_of_grammar hP seed_grammar seed_sep_odd seam_sep_odd)
    hz10b

end Tile.Section4.Round3.OwnedFamAssembly

#print axioms Tile.Section4.Round3.OwnedFamAssembly.owned_odd_of_parts
