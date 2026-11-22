/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Origin.LabelChars
import all Tile.Construction.Family.OriginEProbeData
import all Init.Prelude
import all Init.Core
import all Init.Data.Repr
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
import all Init.Meta.Defs
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Init.Data.Ord.String
import all Init.Data.Array.Basic
import all Init.WF
import all Std.Data.TreeMap.Basic
import all Init.Control.StateRef
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Init.Data.ByteArray.Basic
import all Init.Dynamic
import all Init.Data.BitVec.Basic
import all Init.Data.Ord.Basic
import all Std.Data.DTreeMap.Internal.Operations
import all Init.Omega.Constraint
import all Init.Data.Option.Basic
import all Init.Data.Int.Basic
import all Init.System.IO
import all Init.Data.UInt.BasicAux
import all Init.Data.Ord.UInt
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Init.Data.Fin.Basic
import all Init.Util
import all Std.Data.DTreeMap.Basic
import all Init.System.ST
import all Init.GetElem
import all Init.Data.Nat.Basic
import all Tile.Construction.Family.OriginELabelCert

@[expose] public section


/-!
# The extended ORIGIN codebook: probe/race labels and the RET/CD′-only labels

The RET/CD′ product `Tile.Construction.Family.OriginERetCDData.nativeKeys` is spelled by literal
strings; only four of its 393 labels are in the probe/race codebook.  `yLabels` lists the other 194
distinct ones (the gate input `c43-r1-RET:ret[D,gate]` among them), sorted.  The extended code `E c`
is the codebook label `c` for `c < 17931` and `yLabels[c - 17931]` above.

* `E_injective`: `E` is injective on `c < 18125`.  The codebook is strictly sorted
  (`Tile.Construction.Family.OriginELabelCert.strict`); `yLabels` is strictly sorted, and every `y`
  lies strictly between two neighbouring codebook labels (`ygaps`), checked on character lists
  (`yChars`, `Tile.Construction.Origin.LabelChars.labelAt_chars`), never by decoding a string.
* `E_lastC`: every extended label ends in `]`.
* `rc_rows`: the RET/CD′ keys are the decoded rows `rcRows` over `E` (kernel defeq,
  literal against literal).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Origin.Codebook

open Lean Elab Meta
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.IndexTree Tile.Checker.TreeStock
open Tile.Construction.Family.OriginELabelBase (labelAt)
open Tile.Construction.Origin.LabelChars

/-- `chars% "s"`: the character list of the literal `s`, as an explicit list term. -/
elab "chars% " s:str : term => return toExpr s.getString.toList

/-- The RET/CD′ labels outside the probe/race codebook, sorted. -/
def yLabels : List String := [
  "c43-r1-RET:ret[('Acont',),0]",
  "c43-r1-RET:ret[('Acont',),10]",
  "c43-r1-RET:ret[('Acont',),11]",
  "c43-r1-RET:ret[('Acont',),12]",
  "c43-r1-RET:ret[('Acont',),13]",
  "c43-r1-RET:ret[('Acont',),14]",
  "c43-r1-RET:ret[('Acont',),15]",
  "c43-r1-RET:ret[('Acont',),16]",
  "c43-r1-RET:ret[('Acont',),17]",
  "c43-r1-RET:ret[('Acont',),18]",
  "c43-r1-RET:ret[('Acont',),19]",
  "c43-r1-RET:ret[('Acont',),1]",
  "c43-r1-RET:ret[('Acont',),20]",
  "c43-r1-RET:ret[('Acont',),21]",
  "c43-r1-RET:ret[('Acont',),22]",
  "c43-r1-RET:ret[('Acont',),23]",
  "c43-r1-RET:ret[('Acont',),24]",
  "c43-r1-RET:ret[('Acont',),25]",
  "c43-r1-RET:ret[('Acont',),26]",
  "c43-r1-RET:ret[('Acont',),27]",
  "c43-r1-RET:ret[('Acont',),28]",
  "c43-r1-RET:ret[('Acont',),29]",
  "c43-r1-RET:ret[('Acont',),2]",
  "c43-r1-RET:ret[('Acont',),30]",
  "c43-r1-RET:ret[('Acont',),31]",
  "c43-r1-RET:ret[('Acont',),32]",
  "c43-r1-RET:ret[('Acont',),33]",
  "c43-r1-RET:ret[('Acont',),34]",
  "c43-r1-RET:ret[('Acont',),35]",
  "c43-r1-RET:ret[('Acont',),36]",
  "c43-r1-RET:ret[('Acont',),37]",
  "c43-r1-RET:ret[('Acont',),38]",
  "c43-r1-RET:ret[('Acont',),3]",
  "c43-r1-RET:ret[('Acont',),4]",
  "c43-r1-RET:ret[('Acont',),5]",
  "c43-r1-RET:ret[('Acont',),6]",
  "c43-r1-RET:ret[('Acont',),7]",
  "c43-r1-RET:ret[('Acont',),8]",
  "c43-r1-RET:ret[('Acont',),9]",
  "c43-r1-RET:ret[('Ain',),1]",
  "c43-r1-RET:ret[('Ain',),2]",
  "c43-r1-RET:ret[('Ain',),3]",
  "c43-r1-RET:ret[('Ain',),4]",
  "c43-r1-RET:ret[('Ain',),5]",
  "c43-r1-RET:ret[('Ain',),6]",
  "c43-r1-RET:ret[('Ain',),7]",
  "c43-r1-RET:ret[('Astop',),0]",
  "c43-r1-RET:ret[('Astop',),10]",
  "c43-r1-RET:ret[('Astop',),11]",
  "c43-r1-RET:ret[('Astop',),1]",
  "c43-r1-RET:ret[('Astop',),2]",
  "c43-r1-RET:ret[('Astop',),3]",
  "c43-r1-RET:ret[('Astop',),4]",
  "c43-r1-RET:ret[('Astop',),5]",
  "c43-r1-RET:ret[('Astop',),6]",
  "c43-r1-RET:ret[('Astop',),7]",
  "c43-r1-RET:ret[('Astop',),8]",
  "c43-r1-RET:ret[('Astop',),9]",
  "c43-r1-RET:ret[('Bcont',),0]",
  "c43-r1-RET:ret[('Bcont',),10]",
  "c43-r1-RET:ret[('Bcont',),11]",
  "c43-r1-RET:ret[('Bcont',),12]",
  "c43-r1-RET:ret[('Bcont',),13]",
  "c43-r1-RET:ret[('Bcont',),14]",
  "c43-r1-RET:ret[('Bcont',),15]",
  "c43-r1-RET:ret[('Bcont',),16]",
  "c43-r1-RET:ret[('Bcont',),17]",
  "c43-r1-RET:ret[('Bcont',),18]",
  "c43-r1-RET:ret[('Bcont',),19]",
  "c43-r1-RET:ret[('Bcont',),1]",
  "c43-r1-RET:ret[('Bcont',),20]",
  "c43-r1-RET:ret[('Bcont',),21]",
  "c43-r1-RET:ret[('Bcont',),22]",
  "c43-r1-RET:ret[('Bcont',),23]",
  "c43-r1-RET:ret[('Bcont',),24]",
  "c43-r1-RET:ret[('Bcont',),25]",
  "c43-r1-RET:ret[('Bcont',),26]",
  "c43-r1-RET:ret[('Bcont',),27]",
  "c43-r1-RET:ret[('Bcont',),28]",
  "c43-r1-RET:ret[('Bcont',),29]",
  "c43-r1-RET:ret[('Bcont',),2]",
  "c43-r1-RET:ret[('Bcont',),30]",
  "c43-r1-RET:ret[('Bcont',),31]",
  "c43-r1-RET:ret[('Bcont',),3]",
  "c43-r1-RET:ret[('Bcont',),4]",
  "c43-r1-RET:ret[('Bcont',),5]",
  "c43-r1-RET:ret[('Bcont',),6]",
  "c43-r1-RET:ret[('Bcont',),7]",
  "c43-r1-RET:ret[('Bcont',),8]",
  "c43-r1-RET:ret[('Bcont',),9]",
  "c43-r1-RET:ret[('Bin',),0]",
  "c43-r1-RET:ret[('Bin',),10]",
  "c43-r1-RET:ret[('Bin',),11]",
  "c43-r1-RET:ret[('Bin',),12]",
  "c43-r1-RET:ret[('Bin',),13]",
  "c43-r1-RET:ret[('Bin',),14]",
  "c43-r1-RET:ret[('Bin',),15]",
  "c43-r1-RET:ret[('Bin',),16]",
  "c43-r1-RET:ret[('Bin',),17]",
  "c43-r1-RET:ret[('Bin',),1]",
  "c43-r1-RET:ret[('Bin',),2]",
  "c43-r1-RET:ret[('Bin',),3]",
  "c43-r1-RET:ret[('Bin',),4]",
  "c43-r1-RET:ret[('Bin',),5]",
  "c43-r1-RET:ret[('Bin',),6]",
  "c43-r1-RET:ret[('Bin',),7]",
  "c43-r1-RET:ret[('Bin',),8]",
  "c43-r1-RET:ret[('Bin',),9]",
  "c43-r1-RET:ret[('Bstop',),0]",
  "c43-r1-RET:ret[('Bstop',),10]",
  "c43-r1-RET:ret[('Bstop',),11]",
  "c43-r1-RET:ret[('Bstop',),12]",
  "c43-r1-RET:ret[('Bstop',),13]",
  "c43-r1-RET:ret[('Bstop',),14]",
  "c43-r1-RET:ret[('Bstop',),15]",
  "c43-r1-RET:ret[('Bstop',),16]",
  "c43-r1-RET:ret[('Bstop',),17]",
  "c43-r1-RET:ret[('Bstop',),18]",
  "c43-r1-RET:ret[('Bstop',),19]",
  "c43-r1-RET:ret[('Bstop',),1]",
  "c43-r1-RET:ret[('Bstop',),20]",
  "c43-r1-RET:ret[('Bstop',),21]",
  "c43-r1-RET:ret[('Bstop',),22]",
  "c43-r1-RET:ret[('Bstop',),23]",
  "c43-r1-RET:ret[('Bstop',),24]",
  "c43-r1-RET:ret[('Bstop',),25]",
  "c43-r1-RET:ret[('Bstop',),26]",
  "c43-r1-RET:ret[('Bstop',),27]",
  "c43-r1-RET:ret[('Bstop',),2]",
  "c43-r1-RET:ret[('Bstop',),3]",
  "c43-r1-RET:ret[('Bstop',),4]",
  "c43-r1-RET:ret[('Bstop',),5]",
  "c43-r1-RET:ret[('Bstop',),6]",
  "c43-r1-RET:ret[('Bstop',),7]",
  "c43-r1-RET:ret[('Bstop',),8]",
  "c43-r1-RET:ret[('Bstop',),9]",
  "c43-r1-RET:ret[('C',),0]",
  "c43-r1-RET:ret[('C',),10]",
  "c43-r1-RET:ret[('C',),11]",
  "c43-r1-RET:ret[('C',),1]",
  "c43-r1-RET:ret[('C',),2]",
  "c43-r1-RET:ret[('C',),3]",
  "c43-r1-RET:ret[('C',),4]",
  "c43-r1-RET:ret[('C',),5]",
  "c43-r1-RET:ret[('C',),6]",
  "c43-r1-RET:ret[('C',),7]",
  "c43-r1-RET:ret[('C',),8]",
  "c43-r1-RET:ret[('C',),9]",
  "c43-r1-RET:ret[('Dcont',),0]",
  "c43-r1-RET:ret[('Dcont',),10]",
  "c43-r1-RET:ret[('Dcont',),11]",
  "c43-r1-RET:ret[('Dcont',),12]",
  "c43-r1-RET:ret[('Dcont',),13]",
  "c43-r1-RET:ret[('Dcont',),14]",
  "c43-r1-RET:ret[('Dcont',),15]",
  "c43-r1-RET:ret[('Dcont',),16]",
  "c43-r1-RET:ret[('Dcont',),17]",
  "c43-r1-RET:ret[('Dcont',),18]",
  "c43-r1-RET:ret[('Dcont',),19]",
  "c43-r1-RET:ret[('Dcont',),1]",
  "c43-r1-RET:ret[('Dcont',),20]",
  "c43-r1-RET:ret[('Dcont',),21]",
  "c43-r1-RET:ret[('Dcont',),22]",
  "c43-r1-RET:ret[('Dcont',),23]",
  "c43-r1-RET:ret[('Dcont',),24]",
  "c43-r1-RET:ret[('Dcont',),25]",
  "c43-r1-RET:ret[('Dcont',),26]",
  "c43-r1-RET:ret[('Dcont',),27]",
  "c43-r1-RET:ret[('Dcont',),28]",
  "c43-r1-RET:ret[('Dcont',),29]",
  "c43-r1-RET:ret[('Dcont',),2]",
  "c43-r1-RET:ret[('Dcont',),30]",
  "c43-r1-RET:ret[('Dcont',),31]",
  "c43-r1-RET:ret[('Dcont',),32]",
  "c43-r1-RET:ret[('Dcont',),33]",
  "c43-r1-RET:ret[('Dcont',),3]",
  "c43-r1-RET:ret[('Dcont',),4]",
  "c43-r1-RET:ret[('Dcont',),5]",
  "c43-r1-RET:ret[('Dcont',),6]",
  "c43-r1-RET:ret[('Dcont',),7]",
  "c43-r1-RET:ret[('Dcont',),8]",
  "c43-r1-RET:ret[('Dcont',),9]",
  "c43-r1-RET:ret[Ain,cont]",
  "c43-r1-RET:ret[Ain,fork-in]",
  "c43-r1-RET:ret[Ain,stop]",
  "c43-r1-RET:ret[B,entry]",
  "c43-r1-RET:ret[Bin,cont]",
  "c43-r1-RET:ret[Bin,fork-in]",
  "c43-r1-RET:ret[Bin,stop]",
  "c43-r1-RET:ret[D,cont]",
  "c43-r1-RET:ret[D,entry]",
  "c43-r1-RET:ret[D,gate]",
  "c43-r1-RET:ret[D,stop]",
  "c43-r1-RET:ret[konn]"]

/-- Their character lists. -/
def yChars : List (List Char) := [
  chars% "c43-r1-RET:ret[('Acont',),0]",
  chars% "c43-r1-RET:ret[('Acont',),10]",
  chars% "c43-r1-RET:ret[('Acont',),11]",
  chars% "c43-r1-RET:ret[('Acont',),12]",
  chars% "c43-r1-RET:ret[('Acont',),13]",
  chars% "c43-r1-RET:ret[('Acont',),14]",
  chars% "c43-r1-RET:ret[('Acont',),15]",
  chars% "c43-r1-RET:ret[('Acont',),16]",
  chars% "c43-r1-RET:ret[('Acont',),17]",
  chars% "c43-r1-RET:ret[('Acont',),18]",
  chars% "c43-r1-RET:ret[('Acont',),19]",
  chars% "c43-r1-RET:ret[('Acont',),1]",
  chars% "c43-r1-RET:ret[('Acont',),20]",
  chars% "c43-r1-RET:ret[('Acont',),21]",
  chars% "c43-r1-RET:ret[('Acont',),22]",
  chars% "c43-r1-RET:ret[('Acont',),23]",
  chars% "c43-r1-RET:ret[('Acont',),24]",
  chars% "c43-r1-RET:ret[('Acont',),25]",
  chars% "c43-r1-RET:ret[('Acont',),26]",
  chars% "c43-r1-RET:ret[('Acont',),27]",
  chars% "c43-r1-RET:ret[('Acont',),28]",
  chars% "c43-r1-RET:ret[('Acont',),29]",
  chars% "c43-r1-RET:ret[('Acont',),2]",
  chars% "c43-r1-RET:ret[('Acont',),30]",
  chars% "c43-r1-RET:ret[('Acont',),31]",
  chars% "c43-r1-RET:ret[('Acont',),32]",
  chars% "c43-r1-RET:ret[('Acont',),33]",
  chars% "c43-r1-RET:ret[('Acont',),34]",
  chars% "c43-r1-RET:ret[('Acont',),35]",
  chars% "c43-r1-RET:ret[('Acont',),36]",
  chars% "c43-r1-RET:ret[('Acont',),37]",
  chars% "c43-r1-RET:ret[('Acont',),38]",
  chars% "c43-r1-RET:ret[('Acont',),3]",
  chars% "c43-r1-RET:ret[('Acont',),4]",
  chars% "c43-r1-RET:ret[('Acont',),5]",
  chars% "c43-r1-RET:ret[('Acont',),6]",
  chars% "c43-r1-RET:ret[('Acont',),7]",
  chars% "c43-r1-RET:ret[('Acont',),8]",
  chars% "c43-r1-RET:ret[('Acont',),9]",
  chars% "c43-r1-RET:ret[('Ain',),1]",
  chars% "c43-r1-RET:ret[('Ain',),2]",
  chars% "c43-r1-RET:ret[('Ain',),3]",
  chars% "c43-r1-RET:ret[('Ain',),4]",
  chars% "c43-r1-RET:ret[('Ain',),5]",
  chars% "c43-r1-RET:ret[('Ain',),6]",
  chars% "c43-r1-RET:ret[('Ain',),7]",
  chars% "c43-r1-RET:ret[('Astop',),0]",
  chars% "c43-r1-RET:ret[('Astop',),10]",
  chars% "c43-r1-RET:ret[('Astop',),11]",
  chars% "c43-r1-RET:ret[('Astop',),1]",
  chars% "c43-r1-RET:ret[('Astop',),2]",
  chars% "c43-r1-RET:ret[('Astop',),3]",
  chars% "c43-r1-RET:ret[('Astop',),4]",
  chars% "c43-r1-RET:ret[('Astop',),5]",
  chars% "c43-r1-RET:ret[('Astop',),6]",
  chars% "c43-r1-RET:ret[('Astop',),7]",
  chars% "c43-r1-RET:ret[('Astop',),8]",
  chars% "c43-r1-RET:ret[('Astop',),9]",
  chars% "c43-r1-RET:ret[('Bcont',),0]",
  chars% "c43-r1-RET:ret[('Bcont',),10]",
  chars% "c43-r1-RET:ret[('Bcont',),11]",
  chars% "c43-r1-RET:ret[('Bcont',),12]",
  chars% "c43-r1-RET:ret[('Bcont',),13]",
  chars% "c43-r1-RET:ret[('Bcont',),14]",
  chars% "c43-r1-RET:ret[('Bcont',),15]",
  chars% "c43-r1-RET:ret[('Bcont',),16]",
  chars% "c43-r1-RET:ret[('Bcont',),17]",
  chars% "c43-r1-RET:ret[('Bcont',),18]",
  chars% "c43-r1-RET:ret[('Bcont',),19]",
  chars% "c43-r1-RET:ret[('Bcont',),1]",
  chars% "c43-r1-RET:ret[('Bcont',),20]",
  chars% "c43-r1-RET:ret[('Bcont',),21]",
  chars% "c43-r1-RET:ret[('Bcont',),22]",
  chars% "c43-r1-RET:ret[('Bcont',),23]",
  chars% "c43-r1-RET:ret[('Bcont',),24]",
  chars% "c43-r1-RET:ret[('Bcont',),25]",
  chars% "c43-r1-RET:ret[('Bcont',),26]",
  chars% "c43-r1-RET:ret[('Bcont',),27]",
  chars% "c43-r1-RET:ret[('Bcont',),28]",
  chars% "c43-r1-RET:ret[('Bcont',),29]",
  chars% "c43-r1-RET:ret[('Bcont',),2]",
  chars% "c43-r1-RET:ret[('Bcont',),30]",
  chars% "c43-r1-RET:ret[('Bcont',),31]",
  chars% "c43-r1-RET:ret[('Bcont',),3]",
  chars% "c43-r1-RET:ret[('Bcont',),4]",
  chars% "c43-r1-RET:ret[('Bcont',),5]",
  chars% "c43-r1-RET:ret[('Bcont',),6]",
  chars% "c43-r1-RET:ret[('Bcont',),7]",
  chars% "c43-r1-RET:ret[('Bcont',),8]",
  chars% "c43-r1-RET:ret[('Bcont',),9]",
  chars% "c43-r1-RET:ret[('Bin',),0]",
  chars% "c43-r1-RET:ret[('Bin',),10]",
  chars% "c43-r1-RET:ret[('Bin',),11]",
  chars% "c43-r1-RET:ret[('Bin',),12]",
  chars% "c43-r1-RET:ret[('Bin',),13]",
  chars% "c43-r1-RET:ret[('Bin',),14]",
  chars% "c43-r1-RET:ret[('Bin',),15]",
  chars% "c43-r1-RET:ret[('Bin',),16]",
  chars% "c43-r1-RET:ret[('Bin',),17]",
  chars% "c43-r1-RET:ret[('Bin',),1]",
  chars% "c43-r1-RET:ret[('Bin',),2]",
  chars% "c43-r1-RET:ret[('Bin',),3]",
  chars% "c43-r1-RET:ret[('Bin',),4]",
  chars% "c43-r1-RET:ret[('Bin',),5]",
  chars% "c43-r1-RET:ret[('Bin',),6]",
  chars% "c43-r1-RET:ret[('Bin',),7]",
  chars% "c43-r1-RET:ret[('Bin',),8]",
  chars% "c43-r1-RET:ret[('Bin',),9]",
  chars% "c43-r1-RET:ret[('Bstop',),0]",
  chars% "c43-r1-RET:ret[('Bstop',),10]",
  chars% "c43-r1-RET:ret[('Bstop',),11]",
  chars% "c43-r1-RET:ret[('Bstop',),12]",
  chars% "c43-r1-RET:ret[('Bstop',),13]",
  chars% "c43-r1-RET:ret[('Bstop',),14]",
  chars% "c43-r1-RET:ret[('Bstop',),15]",
  chars% "c43-r1-RET:ret[('Bstop',),16]",
  chars% "c43-r1-RET:ret[('Bstop',),17]",
  chars% "c43-r1-RET:ret[('Bstop',),18]",
  chars% "c43-r1-RET:ret[('Bstop',),19]",
  chars% "c43-r1-RET:ret[('Bstop',),1]",
  chars% "c43-r1-RET:ret[('Bstop',),20]",
  chars% "c43-r1-RET:ret[('Bstop',),21]",
  chars% "c43-r1-RET:ret[('Bstop',),22]",
  chars% "c43-r1-RET:ret[('Bstop',),23]",
  chars% "c43-r1-RET:ret[('Bstop',),24]",
  chars% "c43-r1-RET:ret[('Bstop',),25]",
  chars% "c43-r1-RET:ret[('Bstop',),26]",
  chars% "c43-r1-RET:ret[('Bstop',),27]",
  chars% "c43-r1-RET:ret[('Bstop',),2]",
  chars% "c43-r1-RET:ret[('Bstop',),3]",
  chars% "c43-r1-RET:ret[('Bstop',),4]",
  chars% "c43-r1-RET:ret[('Bstop',),5]",
  chars% "c43-r1-RET:ret[('Bstop',),6]",
  chars% "c43-r1-RET:ret[('Bstop',),7]",
  chars% "c43-r1-RET:ret[('Bstop',),8]",
  chars% "c43-r1-RET:ret[('Bstop',),9]",
  chars% "c43-r1-RET:ret[('C',),0]",
  chars% "c43-r1-RET:ret[('C',),10]",
  chars% "c43-r1-RET:ret[('C',),11]",
  chars% "c43-r1-RET:ret[('C',),1]",
  chars% "c43-r1-RET:ret[('C',),2]",
  chars% "c43-r1-RET:ret[('C',),3]",
  chars% "c43-r1-RET:ret[('C',),4]",
  chars% "c43-r1-RET:ret[('C',),5]",
  chars% "c43-r1-RET:ret[('C',),6]",
  chars% "c43-r1-RET:ret[('C',),7]",
  chars% "c43-r1-RET:ret[('C',),8]",
  chars% "c43-r1-RET:ret[('C',),9]",
  chars% "c43-r1-RET:ret[('Dcont',),0]",
  chars% "c43-r1-RET:ret[('Dcont',),10]",
  chars% "c43-r1-RET:ret[('Dcont',),11]",
  chars% "c43-r1-RET:ret[('Dcont',),12]",
  chars% "c43-r1-RET:ret[('Dcont',),13]",
  chars% "c43-r1-RET:ret[('Dcont',),14]",
  chars% "c43-r1-RET:ret[('Dcont',),15]",
  chars% "c43-r1-RET:ret[('Dcont',),16]",
  chars% "c43-r1-RET:ret[('Dcont',),17]",
  chars% "c43-r1-RET:ret[('Dcont',),18]",
  chars% "c43-r1-RET:ret[('Dcont',),19]",
  chars% "c43-r1-RET:ret[('Dcont',),1]",
  chars% "c43-r1-RET:ret[('Dcont',),20]",
  chars% "c43-r1-RET:ret[('Dcont',),21]",
  chars% "c43-r1-RET:ret[('Dcont',),22]",
  chars% "c43-r1-RET:ret[('Dcont',),23]",
  chars% "c43-r1-RET:ret[('Dcont',),24]",
  chars% "c43-r1-RET:ret[('Dcont',),25]",
  chars% "c43-r1-RET:ret[('Dcont',),26]",
  chars% "c43-r1-RET:ret[('Dcont',),27]",
  chars% "c43-r1-RET:ret[('Dcont',),28]",
  chars% "c43-r1-RET:ret[('Dcont',),29]",
  chars% "c43-r1-RET:ret[('Dcont',),2]",
  chars% "c43-r1-RET:ret[('Dcont',),30]",
  chars% "c43-r1-RET:ret[('Dcont',),31]",
  chars% "c43-r1-RET:ret[('Dcont',),32]",
  chars% "c43-r1-RET:ret[('Dcont',),33]",
  chars% "c43-r1-RET:ret[('Dcont',),3]",
  chars% "c43-r1-RET:ret[('Dcont',),4]",
  chars% "c43-r1-RET:ret[('Dcont',),5]",
  chars% "c43-r1-RET:ret[('Dcont',),6]",
  chars% "c43-r1-RET:ret[('Dcont',),7]",
  chars% "c43-r1-RET:ret[('Dcont',),8]",
  chars% "c43-r1-RET:ret[('Dcont',),9]",
  chars% "c43-r1-RET:ret[Ain,cont]",
  chars% "c43-r1-RET:ret[Ain,fork-in]",
  chars% "c43-r1-RET:ret[Ain,stop]",
  chars% "c43-r1-RET:ret[B,entry]",
  chars% "c43-r1-RET:ret[Bin,cont]",
  chars% "c43-r1-RET:ret[Bin,fork-in]",
  chars% "c43-r1-RET:ret[Bin,stop]",
  chars% "c43-r1-RET:ret[D,cont]",
  chars% "c43-r1-RET:ret[D,entry]",
  chars% "c43-r1-RET:ret[D,gate]",
  chars% "c43-r1-RET:ret[D,stop]",
  chars% "c43-r1-RET:ret[konn]"]

-- `yLabels` spelled by `yChars` (kernel defeq, literal against `String.ofList`).
kernel_rfl y_chars : yLabels = yChars.map String.ofList

/-- The insertion position of each `yLabels` entry in the codebook. -/
def ygaps : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 94, 94,
    94, 94, 94, 94, 94, 94, 94, 94, 94, 94]

/-- The extended codebook. -/
def E (c : Nat) : String := if c < 17931 then labelAt c else yLabels.getD (c - 17931) ""

/-- The checks on the 194 extra labels, on character lists. -/
noncomputable def yCheck : Bool :=
  decide (yChars.length = 194) && decide (ygaps.length = 194) &&
  (List.range 194).all (fun m =>
    let y := yChars.getD m []
    let g := ygaps.getD m 0
    decide (0 < g) && decide (g < 17931) && (y.getLast? == some ']') &&
    (match charsTree.get? (g - 1), charsTree.get? g with
     | some a, some b => decide (a < y) && decide (y < b)
     | _, _ => false)) &&
  (List.range 193).all (fun m => decide (yChars.getD m [] < yChars.getD (m + 1) []))

theorem yCheck_true : yCheck = true := by decide +kernel

theorem yLabels_length : yLabels.length = 194 := by
  rw [y_chars, List.length_map]
  have h := yCheck_true
  simp only [yCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem yLabel_eq (m : Nat) (hm : m < 194) :
    yLabels.getD m "" = String.ofList (yChars.getD m []) := by
  have hl : yChars.length = 194 := by rw [← yLabels_length, y_chars, List.length_map]
  rw [List.getD_eq_getElem _ _ (by rw [yLabels_length]; exact hm),
    List.getD_eq_getElem _ _ (by rw [hl]; exact hm)]
  simp only [y_chars, List.getElem_map]

theorem string_lt_of (a b : List Char) (h : a < b) : String.ofList a < String.ofList b := by
  show (String.ofList a).toList < (String.ofList b).toList
  rw [String.toList_ofList, String.toList_ofList]
  exact h

/-- The gap facts of entry `m`. -/
theorem y_gap (m : Nat) (hm : m < 194) :
    0 < ygaps.getD m 0 ∧ ygaps.getD m 0 < 17931 ∧
      labelAt (ygaps.getD m 0 - 1) < yLabels.getD m "" ∧
      yLabels.getD m "" < labelAt (ygaps.getD m 0) ∧
      (yChars.getD m []).getLast? = some ']' := by
  have h := yCheck_true
  simp only [yCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hm' := h.1.2 m hm
  simp only [decide_eq_true_eq, beq_iff_eq] at hm'
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hm'
  obtain ⟨a, ha, hae, -⟩ := labelAt_chars _ (by omega : ygaps.getD m 0 - 1 < 17931)
  obtain ⟨b, hb, hbe, -⟩ := labelAt_chars _ h1
  rw [ha, hb] at h3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  refine ⟨h0, h1, ?_, ?_, h2⟩
  · rw [hae, yLabel_eq m hm]; exact string_lt_of _ _ h3.1
  · rw [hbe, yLabel_eq m hm]; exact string_lt_of _ _ h3.2

theorem y_step (m : Nat) (hm : m + 1 < 194) : yLabels.getD m "" < yLabels.getD (m + 1) "" := by
  have h := yCheck_true
  simp only [yCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rw [yLabel_eq m (by omega), yLabel_eq (m + 1) hm]
  exact string_lt_of _ _ (h.2 m (by omega))

theorem y_strict (m n : Nat) (hmn : m < n) (hn : n < 194) :
    yLabels.getD m "" < yLabels.getD n "" := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n
    · subst h; exact y_step m hn
    · exact String.lt_trans (ih (by omega) (by omega)) (y_step n hn)

theorem label_le (c d : Nat) (h : c ≤ d) (hd : d < 17931) : ¬ labelAt d < labelAt c := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact String.lt_asymm (Tile.Construction.Family.OriginELabelCert.strict c d h hd)
  · exact String.lt_irrefl _

/-- A Y label is not a codebook label. -/
theorem y_ne_label (m : Nat) (hm : m < 194) (c : Nat) (hc : c < 17931) :
    labelAt c ≠ yLabels.getD m "" := by
  obtain ⟨h0, h1, hlo, hhi, -⟩ := y_gap m hm
  intro he
  by_cases hcg : c < ygaps.getD m 0
  · rw [← he] at hlo
    exact label_le c _ (by omega) (by omega) hlo
  · rw [← he] at hhi
    exact label_le _ c (by omega) hc hhi

/-- **The extended codebook is injective.** -/
theorem E_injective (c d : Nat) (hc : c < 18125) (hd : d < 18125) (h : E c = E d) : c = d := by
  unfold E at h
  by_cases hc' : c < 17931 <;> by_cases hd' : d < 17931 <;> simp only [hc', hd', ↓reduceIte] at h
  · have := Tile.Construction.Family.OriginELabelCert.label_injective (a₁ := ⟨c, hc'⟩)
      (a₂ := ⟨d, hd'⟩) h
    exact congrArg Fin.val this
  · exact absurd h (y_ne_label _ (by omega) c hc')
  · exact absurd h.symm (y_ne_label _ (by omega) d hd')
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact String.ne_of_lt (y_strict (c - 17931) (d - 17931) (by omega) (by omega)) h
    · exact String.ne_of_lt (y_strict (d - 17931) (c - 17931) (by omega) (by omega)) h.symm

/-- **Every extended label ends in `]`.** -/
theorem E_lastC (c : Nat) (hc : c < 18125) : LastC (E c) := by
  unfold E
  by_cases hc' : c < 17931
  · simp only [hc', ↓reduceIte]; exact codebook_lastC c hc'
  · simp only [hc', ↓reduceIte]
    unfold LastC
    rw [yLabel_eq _ (by omega), String.toList_ofList]
    exact (y_gap _ (by omega)).2.2.2.2

/-! ## The RET/CD′ keys as coded rows -/

/-- Decode a face code over the extended codebook. -/
def dp : Nat → Option String
  | 0 => none
  | c + 1 => some (E c)

/-- The RET/CD′ key of a coded row. -/
def rcDecode (r : TileRow) : PhysicalTile 3 String :=
  Tile.Construction.Family.OriginERetCDData.mk (dp r.xmCode) (dp r.xpCode) (dp r.ymCode)
      (dp r.ypCode)
    (dp r.zmCode) (dp r.zpCode)

/-- The RET/CD′ keys as rows of extended codes. -/
def rcRows : List TileRow := [
  ⟨0, 0, 0, 0, 17957, 17958⟩,
  ⟨0, 0, 0, 0, 17958, 17959⟩,
  ⟨0, 0, 0, 0, 17959, 17960⟩,
  ⟨0, 0, 0, 0, 17960, 17961⟩,
  ⟨0, 0, 0, 0, 17961, 17962⟩,
  ⟨0, 0, 0, 0, 17962, 17963⟩,
  ⟨0, 0, 0, 0, 17972, 17971⟩,
  ⟨0, 0, 0, 0, 17973, 17972⟩,
  ⟨0, 0, 0, 0, 17974, 17973⟩,
  ⟨0, 0, 0, 0, 17975, 17974⟩,
  ⟨0, 0, 0, 0, 17976, 17975⟩,
  ⟨0, 0, 0, 0, 17977, 17976⟩,
  ⟨0, 0, 0, 0, 17979, 17980⟩,
  ⟨0, 0, 0, 0, 17986, 17987⟩,
  ⟨0, 0, 0, 0, 17987, 17988⟩,
  ⟨0, 0, 0, 0, 17988, 17989⟩,
  ⟨0, 0, 0, 0, 17989, 17979⟩,
  ⟨0, 0, 0, 0, 18000, 18002⟩,
  ⟨0, 0, 0, 0, 18002, 18003⟩,
  ⟨0, 0, 0, 0, 18003, 18004⟩,
  ⟨0, 0, 0, 0, 18004, 18005⟩,
  ⟨0, 0, 0, 0, 18005, 18006⟩,
  ⟨0, 0, 0, 0, 18006, 18007⟩,
  ⟨0, 0, 0, 0, 18007, 18008⟩,
  ⟨0, 0, 0, 0, 18008, 18009⟩,
  ⟨0, 0, 0, 0, 18009, 18010⟩,
  ⟨0, 0, 0, 0, 18010, 18011⟩,
  ⟨0, 0, 0, 0, 18011, 18013⟩,
  ⟨0, 0, 0, 0, 18013, 18014⟩,
  ⟨0, 0, 0, 0, 18023, 18039⟩,
  ⟨0, 0, 0, 0, 18024, 18023⟩,
  ⟨0, 0, 0, 0, 18025, 18024⟩,
  ⟨0, 0, 0, 0, 18026, 18025⟩,
  ⟨0, 0, 0, 0, 18027, 18026⟩,
  ⟨0, 0, 0, 0, 18028, 18027⟩,
  ⟨0, 0, 0, 0, 18037, 18036⟩,
  ⟨0, 0, 0, 0, 18038, 18037⟩,
  ⟨0, 0, 0, 0, 18039, 18038⟩,
  ⟨0, 0, 0, 0, 18050, 18052⟩,
  ⟨0, 0, 0, 0, 18052, 18053⟩,
  ⟨0, 0, 0, 0, 18053, 18054⟩,
  ⟨0, 0, 0, 0, 18054, 18055⟩,
  ⟨0, 0, 0, 0, 18055, 18056⟩,
  ⟨0, 0, 0, 0, 18056, 18057⟩,
  ⟨0, 0, 0, 0, 18057, 18058⟩,
  ⟨0, 0, 0, 0, 18058, 18059⟩,
  ⟨0, 0, 0, 0, 18061, 18062⟩,
  ⟨0, 0, 0, 0, 18062, 18063⟩,
  ⟨0, 0, 0, 0, 18063, 18064⟩,
  ⟨0, 0, 0, 0, 18119, 18030⟩,
  ⟨0, 0, 0, 17985, 0, 17986⟩,
  ⟨0, 0, 0, 17999, 0, 18000⟩,
  ⟨0, 0, 0, 18049, 0, 18050⟩,
  ⟨0, 0, 0, 18075, 18074, 0⟩,
  ⟨0, 0, 0, 18078, 18077, 0⟩,
  ⟨0, 0, 0, 18117, 18022, 0⟩,
  ⟨0, 0, 17978, 0, 18116, 0⟩,
  ⟨0, 0, 17983, 17982, 0, 0⟩,
  ⟨0, 0, 17984, 17983, 0, 0⟩,
  ⟨0, 0, 17985, 17984, 0, 0⟩,
  ⟨0, 0, 17990, 18118, 0, 0⟩,
  ⟨0, 0, 17991, 18021, 0, 0⟩,
  ⟨0, 0, 17992, 17991, 0, 0⟩,
  ⟨0, 0, 17993, 17992, 0, 0⟩,
  ⟨0, 0, 17994, 17993, 0, 0⟩,
  ⟨0, 0, 17995, 17994, 0, 0⟩,
  ⟨0, 0, 17996, 17995, 0, 0⟩,
  ⟨0, 0, 17997, 17996, 0, 0⟩,
  ⟨0, 0, 17998, 17997, 0, 0⟩,
  ⟨0, 0, 17999, 17998, 0, 0⟩,
  ⟨0, 0, 18001, 17990, 0, 0⟩,
  ⟨0, 0, 18012, 18001, 0, 0⟩,
  ⟨0, 0, 18018, 18017, 0, 0⟩,
  ⟨0, 0, 18019, 18018, 0, 0⟩,
  ⟨0, 0, 18020, 18019, 0, 0⟩,
  ⟨0, 0, 18021, 18020, 0, 0⟩,
  ⟨0, 0, 18034, 18035, 0, 0⟩,
  ⟨0, 0, 18035, 0, 18036, 0⟩,
  ⟨0, 0, 18041, 18067, 0, 0⟩,
  ⟨0, 0, 18042, 18041, 0, 0⟩,
  ⟨0, 0, 18045, 18044, 0, 0⟩,
  ⟨0, 0, 18046, 18045, 0, 0⟩,
  ⟨0, 0, 18047, 18046, 0, 0⟩,
  ⟨0, 0, 18048, 18047, 0, 0⟩,
  ⟨0, 0, 18049, 18048, 0, 0⟩,
  ⟨0, 0, 18068, 18071, 0, 0⟩,
  ⟨0, 0, 18071, 18072, 0, 0⟩,
  ⟨0, 0, 18072, 18073, 0, 0⟩,
  ⟨0, 0, 18073, 0, 0, 18074⟩,
  ⟨0, 0, 18075, 18076, 0, 0⟩,
  ⟨0, 0, 18076, 0, 0, 18077⟩,
  ⟨0, 0, 18104, 0, 0, 18105⟩,
  ⟨0, 0, 18117, 0, 17980, 0⟩,
  ⟨0, 0, 18117, 0, 18014, 0⟩,
  ⟨0, 0, 18123, 18124, 0, 0⟩,
  ⟨0, 0, 18124, 18122, 18121, 0⟩,
  ⟨0, 17952, 0, 0, 0, 17953⟩,
  ⟨0, 17956, 0, 0, 0, 17957⟩,
  ⟨0, 2, 0, 0, 17971, 0⟩,
  ⟨0, 17981, 17982, 0, 0, 0⟩,
  ⟨0, 18016, 18017, 0, 0, 0⟩,
  ⟨0, 18029, 0, 0, 18030, 0⟩,
  ⟨0, 18031, 0, 0, 0, 18022⟩,
  ⟨0, 18043, 18044, 0, 0, 0⟩,
  ⟨0, 18051, 18040, 0, 0, 0⟩,
  ⟨0, 18066, 18067, 0, 0, 0⟩,
  ⟨0, 18070, 18069, 0, 0, 0⟩,
  ⟨0, 18079, 18078, 0, 0, 0⟩,
  ⟨0, 18103, 0, 18104, 0, 0⟩,
  ⟨0, 18106, 18122, 0, 0, 0⟩,
  ⟨0, 18115, 0, 0, 0, 17977⟩,
  ⟨0, 18120, 0, 18040, 0, 0⟩,
  ⟨0, 18125, 0, 18068, 0, 0⟩,
  ⟨17932, 0, 0, 0, 0, 18114⟩,
  ⟨17933, 17970, 0, 0, 0, 0⟩,
  ⟨17934, 17933, 0, 0, 0, 0⟩,
  ⟨17935, 17934, 0, 0, 0, 0⟩,
  ⟨17936, 17935, 0, 0, 0, 0⟩,
  ⟨17937, 17936, 0, 0, 0, 0⟩,
  ⟨17938, 17937, 0, 0, 0, 0⟩,
  ⟨17939, 17938, 0, 0, 0, 0⟩,
  ⟨17940, 17939, 0, 0, 0, 0⟩,
  ⟨17941, 17940, 0, 0, 0, 0⟩,
  ⟨17942, 17941, 0, 0, 0, 0⟩,
  ⟨17943, 17932, 0, 0, 0, 0⟩,
  ⟨17944, 17942, 0, 0, 0, 0⟩,
  ⟨17945, 17944, 0, 0, 0, 0⟩,
  ⟨17946, 17945, 0, 0, 0, 0⟩,
  ⟨17947, 17946, 0, 0, 0, 0⟩,
  ⟨17948, 17947, 0, 0, 0, 0⟩,
  ⟨17949, 17948, 0, 0, 0, 0⟩,
  ⟨17950, 17949, 0, 0, 0, 0⟩,
  ⟨17951, 17950, 0, 0, 0, 0⟩,
  ⟨17952, 17951, 0, 0, 0, 0⟩,
  ⟨17954, 17943, 0, 0, 0, 0⟩,
  ⟨17955, 0, 0, 0, 17953, 0⟩,
  ⟨17956, 17955, 0, 0, 0, 0⟩,
  ⟨17964, 17954, 0, 0, 0, 0⟩,
  ⟨17965, 17964, 0, 0, 0, 0⟩,
  ⟨17966, 17965, 0, 0, 0, 0⟩,
  ⟨17967, 17966, 0, 0, 0, 0⟩,
  ⟨17968, 17967, 0, 0, 0, 0⟩,
  ⟨17969, 17968, 0, 0, 0, 0⟩,
  ⟨17970, 17969, 0, 0, 0, 0⟩,
  ⟨2, 94, 0, 0, 0, 0⟩,
  ⟨17981, 0, 0, 17978, 0, 0⟩,
  ⟨18015, 0, 0, 18012, 0, 0⟩,
  ⟨18016, 18015, 0, 0, 0, 0⟩,
  ⟨18029, 0, 0, 0, 0, 18028⟩,
  ⟨18031, 18032, 0, 0, 0, 0⟩,
  ⟨18032, 18033, 0, 0, 0, 0⟩,
  ⟨18033, 0, 0, 18034, 0, 0⟩,
  ⟨18043, 0, 0, 18042, 0, 0⟩,
  ⟨18051, 18060, 0, 0, 0, 0⟩,
  ⟨18060, 0, 0, 0, 0, 18061⟩,
  ⟨18065, 0, 0, 0, 18064, 0⟩,
  ⟨18066, 18065, 0, 0, 0, 0⟩,
  ⟨18070, 0, 18122, 0, 0, 0⟩,
  ⟨18079, 0, 0, 18069, 0, 0⟩,
  ⟨18080, 0, 0, 0, 0, 18121⟩,
  ⟨18081, 18113, 0, 0, 0, 0⟩,
  ⟨18082, 18081, 0, 0, 0, 0⟩,
  ⟨18083, 18082, 0, 0, 0, 0⟩,
  ⟨18084, 18083, 0, 0, 0, 0⟩,
  ⟨18085, 18084, 0, 0, 0, 0⟩,
  ⟨18086, 18085, 0, 0, 0, 0⟩,
  ⟨18087, 18086, 0, 0, 0, 0⟩,
  ⟨18088, 18087, 0, 0, 0, 0⟩,
  ⟨18089, 18088, 0, 0, 0, 0⟩,
  ⟨18090, 18089, 0, 0, 0, 0⟩,
  ⟨18091, 18080, 0, 0, 0, 0⟩,
  ⟨18092, 18090, 0, 0, 0, 0⟩,
  ⟨18093, 18092, 0, 0, 0, 0⟩,
  ⟨18094, 18093, 0, 0, 0, 0⟩,
  ⟨18095, 18094, 0, 0, 0, 0⟩,
  ⟨18096, 18095, 0, 0, 0, 0⟩,
  ⟨18097, 18096, 0, 0, 0, 0⟩,
  ⟨18098, 18097, 0, 0, 0, 0⟩,
  ⟨18099, 18098, 0, 0, 0, 0⟩,
  ⟨18100, 18099, 0, 0, 0, 0⟩,
  ⟨18101, 18100, 0, 0, 0, 0⟩,
  ⟨18102, 18091, 0, 0, 0, 0⟩,
  ⟨18103, 18101, 0, 0, 0, 0⟩,
  ⟨18106, 0, 0, 0, 18105, 0⟩,
  ⟨18107, 18102, 0, 0, 0, 0⟩,
  ⟨18108, 18107, 0, 0, 0, 0⟩,
  ⟨18109, 18108, 0, 0, 0, 0⟩,
  ⟨18110, 18109, 0, 0, 0, 0⟩,
  ⟨18111, 18110, 0, 0, 0, 0⟩,
  ⟨18112, 18111, 0, 0, 0, 0⟩,
  ⟨18113, 18112, 0, 0, 0, 0⟩,
  ⟨94, 0, 0, 0, 17963, 0⟩,
  ⟨18115, 0, 0, 0, 18114, 18116⟩,
  ⟨18120, 0, 18118, 0, 0, 18119⟩,
  ⟨18125, 0, 0, 0, 18059, 0⟩]

-- **The RET/CD′ keys are the decoded rows** (kernel defeq, literal against literal).
kernel_rfl rc_rows : Tile.Construction.Family.OriginERetCDData.nativeKeys = rcRows.map rcDecode

/-- The seal's ORIGIN port code and the gate's input code. -/
abbrev cS : Nat := 7799
abbrev cG : Nat := 18122

theorem E_cS : E cS = "c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" := by
  decide +kernel

theorem E_cG : E cG = "c43-r1-RET:ret[D,gate]" := by decide +kernel

end Tile.Construction.Origin.Codebook

#print axioms Tile.Construction.Origin.Codebook.E_injective
#print axioms Tile.Construction.Origin.Codebook.E_lastC
#print axioms Tile.Construction.Origin.Codebook.rc_rows
#print axioms Tile.Construction.Origin.Codebook.E_cS
#print axioms Tile.Construction.Origin.Codebook.E_cG
