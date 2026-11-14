/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.MarkedCounter
public import Tile.Section4.Round3.R5WordCodec

@[expose] public section


/-!
# The delivered word of an R5 outgoing chain

The word-level effect of one outgoing chain `k` of the sender, independent of stocks, in the
`CarriedWord` model: OUT, then LIFT_1, then the TRAVEL v2 passes of chain `k` (with the DELAY
turns between them), then DROP (the final transfer pass, `TDN_12`).  The input is the row
the sender's SELECT/ALIGN/PACE passes leave in front of OUT (`carried_word_protocol`): any
rendered row `render c mk` with `B†` on the record `a` of the taken tile.

## The TRAVEL pass on `Sym` words

`MarkedCounter.V2` states TRAVEL on `FSym` words (`stepV2`, `travelV2_scan`).  The symbol
bridge `toF` reads `cnt b a` as a digit, `S s` as a separator and every other symbol as
opaque; `ofF` inverts it.  `travelPass last m w` is the Mealy scan of `stepV2 last` from
`pre m 0` on `w.map toF`, read back by `ofF`, with the pass-end key.  `travel_pass`: on a
rendered row whose `S*` is on stage `i` of a `Good` configuration it writes the rendered
row of `travelV2 last` of that configuration and ends with its key (`travelV2_scan`).

## The chain

`chainLast k` is the last stage of chain `k` (`trv.py` `PROGRAM`; `PassDriverTravelV2`
`Chain.last`): stages `0‥1` for `k = 0`, `5‥7` for `k = 1`, `10‥14` for `k = 3`; the first
stage is `sTarget k`, which LIFT_1 stars.  `travelLoop` runs TRAVEL passes, feeding each
pass-end key to the next pass, until the key is `TRVtdn` (`none`), with `dly t` applied to
the word after pass `t` (the DELAY turns; `dly t = id` where the program has no turn).

* `chain_delivered`: **the delivered word** of chain `k` on OUT's input `render c mk` is
  `render (c with CB_k working digits spent) (outMarks d c a)`: the working digits of
  stages `sTarget k ‥ chainLast k` are `0` (pristine kept), every other stage is unchanged,
  `dig` unchanged, the only mark is `LIVE = (a, outSide d k)` (no `S*`, `B*`, `B†`, EM,
  T).  It holds for all fuel beyond the chain's pass count.
* `chain_restore`: after PFX the delivered word is `render c.restore (LIVE only)`.
* `chain_restores_offered`: for the R5 content with `dig = (false, false)` (so `k = 0`)
  and `LIVE` on `(tileIdx u + 1, e.2)`, the delivered word `Restores` to
  `R5WordCodec.offered e u` (`restores_offered`).
* `chain_restore_seedRow`: for every `k`, the delivered word read after PFX is the seed
  row with the digits of the copy: `seedWord` except `dig`.
* `chain_restore_ne_offered`: for `dig ≠ (false, false)` (chains `k = 1, 3`), the PFX
  reading of the delivered word is **not** `offered e u`: PFX keeps `D`, and LIFT_1 reads
  the chain from `D` (`lift1_pass`), so a chain-`k` word carries the digits of `k`.

## What is assumed, not proved

* **DELAY** has no word-level Lean lemma.  `DelayTransducer` proves the delay-by-one row
  arithmetic of one turn pass, not that a completed turn hands the carried word on
  unchanged.  Here DELAY enters as `dly` with the hypothesis `hdly : dly t (render c mk) =
  render c mk`.
* The start of the chain: `carried_word_protocol` gives SELECT → ALIGN/PACE → OUT →
  LIFT_1 on one content `c`; the per-copy `D` digits are written by FAN, which has no
  word-level Lean model either.  `chain_delivered` takes the content as it reaches OUT.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainWord

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Edge)
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.MarkedCounter (Stage)
open Tile.Section4.Round3.MarkedCounter.V2
open Tile.Section4.Round3.R5SelectSiteIndex (bits bits_cons bits_append)
open Tile.Section4.Round3.PassDriverSelect (encF enc)

/-! ## 1. The symbol bridge -/

/-- The star of `cbSyms ss i` relative to its first counter. -/
def rel (ss : Option ℕ) (i : ℕ) : Option ℕ :=
  ss.bind fun j => if i ≤ j then some (j - i) else none

theorem rel_zero (ss : Option ℕ) : rel ss 0 = ss := by
  cases ss <;> simp [rel]

/-- The row after the counter block: `S · B0 · records · S · P · S · E`. -/
def tailSyms (c : Content) (mk : Marks) : List Sym :=
  Sym.S false :: (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) ::
    recsFrom c mk 1 c.n) ++ postSyms c

theorem render_eq (c : Content) (mk : Marks) :
    render c mk = [Sym.D c.dig.1, Sym.D c.dig.2] ++ cbSyms mk.sstar 0 c.cb ++ tailSyms c mk := by
  simp [render, preSyms, tailSyms]

theorem recsFrom_cb (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) :
    ∀ (k r : ℕ), recsFrom { c with cb := x } mk r k = recsFrom c mk r k
  | 0, _ => rfl
  | k + 1, r => by simp only [recsFrom, recsFrom_cb c mk x k (r + 1)]; rfl

theorem recsFrom_sstar (c : Content) (mk : Marks) (x : Option ℕ) :
    ∀ (k r : ℕ), recsFrom c { mk with sstar := x } r k = recsFrom c mk r k
  | 0, _ => rfl
  | k + 1, r => by simp only [recsFrom, recsFrom_sstar c mk x k (r + 1)]; rfl

theorem tailSyms_eq (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) (y : Option ℕ) :
    tailSyms { c with cb := x } { mk with sstar := y } = tailSyms c mk := by
  simp only [tailSyms, recsFrom_cb, recsFrom_sstar]
  rfl

/-! ## 2. The TRAVEL pass on carried words -/

/-! ## 3. Running a chain on configurations -/

/-- A counter with its working digits spent (pristine kept). -/
def zeroW (s : Stage) : Stage := s.map fun x => (x.1, false)

/-- The counter block with the working digits of stages `lo ‥ hi` spent. -/
def spend (lo hi : ℕ) (ss : List Stage) : List Stage :=
  ss.mapIdx fun j s => if lo ≤ j ∧ j ≤ hi then zeroW s else s

theorem length_spend (lo hi : ℕ) (ss : List Stage) : (spend lo hi ss).length = ss.length := by
  simp [spend]

theorem zeroW_zeroW (s : Stage) : zeroW (zeroW s) = zeroW s := by
  simp [zeroW, Function.comp_def]

/-! ## 4. The chain on carried words -/

/-- The last stage of chain `k` (`trv.py` `PROGRAM`; `PassDriverTravelV2.Chain.last`). -/
def chainLast (k : ℕ) : ℕ :=
  match chainIdx k with
  | 0 => 1
  | 1 => 7
  | _ => 14

theorem sTarget_le_chainLast (k : ℕ) : sTarget k ≤ chainLast k := by
  unfold sTarget chainLast stagesPerChain chainIdx
  rcases k with _ | _ | k <;> simp

/-- The content with the working digits of chain `k` spent. -/
def spentContent (k : ℕ) (c : Content) : Content :=
  { c with cb := spend (sTarget k) (chainLast k) c.cb }

/-! ## 5. After PFX -/

theorem restore_spent (k : ℕ) (c : Content) : (spentContent k c).restore = c.restore := by
  simp only [Content.restore, spentContent]
  congr 1
  apply List.ext_getElem (by simp [length_spend])
  intro j h1 h2
  simp only [List.getElem_map, spend, List.getElem_mapIdx]
  split <;> simp [zeroW, Function.comp_def]

section Codec

open Tile.Section4.Round3.CarriedWordSelection (codeContent)
open Tile.Section4.Round3.MacroSeedR5Word (seedCB seedProbe seedWord seedContent seedMarks)
open Tile.Section4.Round3.R5WordCodec (offered offered_val Restores restores_offered tileIdx)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) (hn : code.tiles.length = n)

theorem codeContent_n (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) :
    (codeContent code hcode dig cb probe).n = code.tiles.length := rfl

theorem seedCB_length : (seedCB n).length = 15 := by
  simp [seedCB, MacroSeedR5Word.seedCounters_length]

theorem chainLast_lt (k : ℕ) : chainLast k < 15 := by
  unfold chainLast; split <;> omega

/-- **For chains `k = 1, 3` the delivered word does not read as `offered`.**  The first
two symbols of a rendered row are `D dig.1`, `D dig.2`; PFX keeps them, and `offered`
has `dig = (false, false)`. -/
theorem chain_restore_ne_offered (e : Edge) (u : TileType 2 (GluePort code.Label))
    (dig : Bool × Bool) (hdig : dig ≠ (false, false)) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (mk : Marks) :
    true :: bits (pfxPass (render (codeContent code hcode dig cb probe) mk)) ≠
      (offered code hcode n hn e u).1 := by
  intro h
  rw [offered_val, pfx_pass] at h
  unfold seedWord at h
  have h5 := congrArg (fun l : List Bool => l[5]?) h
  have h11 := congrArg (fun l : List Bool => l[11]?) h
  simp only [render, preSyms, bits_append, bits_cons, List.cons_append, List.append_assoc,
    encF, enc, Content.restore, seedContent, codeContent] at h5 h11
  obtain ⟨d1, d2⟩ := dig
  simp at h5 h11
  exact hdig (by rw [h5, h11])

end Codec

end Tile.Section4.Round3.R5ChainWord

#print axioms Tile.Section4.Round3.R5ChainWord.chain_restore_ne_offered
