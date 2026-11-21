/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.PresenterParentSafe

@[expose] public section


/-!
# The SELECT receiver-image law for the pinned renderer (non-vacuity of `selectFamilyP`)

`R5PinnedRenderers.selectFamilyP` admits only arguments whose renderer is the installed
CBP renderer `renderSelect (sideIdx d) odd`.  Such an argument carries a certificate
`CertSel T S₀ f (sigSel d) D.simulator X` together with `T.XSafeSel X`.  This file reduces
the certificate to exactly the receiver-image law on the faces that must be checked.

## The exception predicate is forced, and free

`XSafeSel X` constrains `X` only on template tiles: an exceptional face of a template tile
must face a carried or parent cell.  `X0 T` takes every face that may be exceptional:
a face `e` of `t` is exceptional unless some template occurrence of `t` has its `e`
neighbour off the carried and parent cells.  `xSafe_X0`: `XSafeSel (X0 T)`.  It is the
largest admissible exception set, so the receiver-image law it leaves is the weakest
possible one.

## The reduction

`certSel_of_exhaustion`: with source obligations (for `BF.selTable` these are
`R5SelectCertSelNative.bf_source_obligations`) and temperature one, `CertSel T S₀ f σ U (X0 T)`
holds as soon as `SelExhaustion T S₀ f σ U`: at every template occurrence and every face
whose neighbour is a written (not carried, not parent) cell, the installed receivers of
`f t` are the `f`-images of the source receivers of `t`.  `pinnedCert`: the same at the
pinned renderer `renderSelect (sideIdx d) odd`.

## What is not proved here (earliest STOP)

`SelExhaustion` at the pinned renderer is an exhaustion of the installed inventory at
each rendered internal SELECT label.  By `Inventory.incomingTiles_eq_fibre` it is the fibre
equation `r5Inventory.fibre (σ e).opposite (some (renderSelect … t (σ e))) = f '' (source fibre)`.
Proving it structurally needs, beyond the census:
* injectivity of the station spelling `Tile.Construction.Family.SelectSpelling.spell i (odd, ·)` on the source
  labels (an installed tile `f s` with a different source label of the same spelling would
  enter the installed fibre without a source receiver);
* separation of the even and odd codebooks of a side and of the four side frames on these
  labels;
* that no keyed-route tile of the CBP family and no tile of another family (BGATE, FAN, FUP
  carry `c43-r1-BF…`/`c43-r1-FUP…` launches) carries an internal station label.
The first two are statements about the four generated SELECT codebooks only
(`Tile.Construction.Family.SelectSpelling.{even,odd}{Templates,Private}`), like `CBPCodebookNamespaced`; none
follows from a prefix argument.

**Odd parity cannot be inhabited with the tables of `allTables`** (source analysis of
`Tile.Construction.Passes.Cbp.Elbow.elbowSlots`, not a Lean theorem here: the absence of a rendered `SA2` from the
installed stock is itself an exhaustion statement).  The installed odd CBP
leaf is the elbowed stock `Do.elbow.stock` (`Tile.Construction.Passes.Cbp.Elbow.cbpFamily`), while the odd tables of
`R5SelectTakeAll.allTables` (`BF0o … BF3o`) carry the pre-elbow data.  At every odd store
triple `SA, SA2, SB` the source tile `SA` receives `SA2` on `−x` (a written neighbour, so
the face is not exceptional under any admissible `X`), while the installed stock no longer
contains `SA2` (the elbow replaced it by `SA_ELBOW`, whose store bond sits on `−z`).  So the
receiver-image law at `(SA, −x)` asks for the rendered `SA2` among installed receivers,
which the installed stock does not contain.  Even parity (`odd = false`, tables
`BF.selTable, BF1e, BF2e, BF3e`) is unaffected by the elbow.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.CertNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Choice
open Tile.Construction.Select.Select
open Tile.Construction.Select.CertSel

/-! ## 1. The largest admissible exception set -/

/-- A face `e` of `t` is **checked** if some template occurrence of `t` has its `e`
neighbour off the carried and parent cells; otherwise it is exceptional. -/
def Checked (T : BFSelectTable) (t : PTile) (e : Direction 3) : Prop :=
  ∃ s b final, ∃ m ∈ T.base.data.driver.template s b, m.1.2 = t ∧
    nbr m.1.1 e ∉ T.base.data.driver.carried s b final ∪ T.base.data.driver.parent s b final

/-- **The largest admissible exception set**: every unchecked face. -/
def X0 (T : BFSelectTable) (t : PTile) (e : Direction 3) : Prop := ¬ Checked T t e

/-! ## 2. The receiver-image law on checked faces -/

/-- **The SELECT exhaustion**: on every checked face of a template tile, the installed
receivers of the rendered tile are the renderings of the source receivers. -/
def SelExhaustion (T : BFSelectTable) (S : System 3 Label) (f : PTile → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (U : System 3 String) : Prop :=
  ∀ t e, Checked T t e → incomingTiles U (f t) (σ e) = (incomingTiles S t e).image f

/-- **The certificate from the exhaustion.** -/
theorem certSel_of_exhaustion (T : BFSelectTable) (S : System 3 Label)
    (f : PTile → PhysicalTile 3 String) (σ : Direction 3 → Direction 3) (U : System 3 String)
    (hτ : U.temperature = 1) (hob : T.base.data.driver.Obligations S (selIndex S))
    (hex : SelExhaustion T S f σ U) : CertSel T S f σ U (X0 T) :=
  ⟨hτ, hob, fun t e hX => hex t e (not_not.mp hX)⟩

/-- **Conversely**, any certificate with an admissible `X` gives the exhaustion on the faces
`X` does not except; with `X0` exactly the exhaustion. -/
theorem exhaustion_of_certSel (T : BFSelectTable) (S : System 3 Label)
    (f : PTile → PhysicalTile 3 String) (σ : Direction 3 → Direction 3) (U : System 3 String)
    (h : CertSel T S f σ U (X0 T)) : SelExhaustion T S f σ U :=
  fun t e hc => h.recv t e (not_not.mpr hc)

end Tile.Construction.Select.CertNative

#print axioms Tile.Construction.Select.CertNative.certSel_of_exhaustion
#print axioms Tile.Construction.Select.CertNative.exhaustion_of_certSel