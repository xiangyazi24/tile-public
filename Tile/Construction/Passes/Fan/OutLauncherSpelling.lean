/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.String
public import Tile.Construction.Family.SelectSpelling
public import Tile.Construction.Labels.StringReplaceCertificate
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap
import all Init.Core
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Decode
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
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Basic
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.Array.DecidableEq
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Init.Data.List.FinRange
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Init.Util
import all Init.GetElem

@[expose] public section


/-! The FAN shared launcher and OUT template 5/station 1 use the same BF
header. Certificates isolate the one header/template substitution and exclude
foreign FAN/FUP prefixes; no family stock or String search iterator is reduced. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.OutLauncherSpelling
open Tile.Construction.Labels.StringReplaceCertificate
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

private def launchText (q : Bool) : String :=
  if q then "c43-r1-BF0:north[north17[base,lo[o,o:kH.out,3]]]"
  else "c43-r1-BF0:north[north17[base,lo[e,e:kH.out,3]]]"

private def launchTemplate (q : Bool) : String :=
  if q then "c43-r1-BF0:north[north17[base,lo[o,o:k{0},3]]]"
  else "c43-r1-BF0:north[north17[base,lo[e,e:k{0},3]]]"

private theorem spell_launch (q : Bool) : spell (.bfLaunch q) = launchText q := by
  cases q <;> rfl

private theorem launch_noFan (q : Bool) (replacement : String) :
    (launchText q).replace "FAN0" replacement = launchText q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · cases q <;> decide
  · cases q <;> decide +kernel

private theorem template_launch (q : Bool) :
    (launchTemplate q).replace "{0}" "H.out" = launchText q := by
  let s := launchTemplate q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨38⟩ (by cases q <;> decide)
  let r : s.toSlice.Pos := s.toSlice.pos ⟨41⟩ (by cases q <;> decide)
  let before := if q then "c43-r1-BF0:north[north17[base,lo[o,o:k"
    else "c43-r1-BF0:north[north17[base,lo[e,e:k"
  have cert : OneMatchCert s "{0}" before ",3]]]" :=
    ⟨p, r, by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  have h := replace_of_oneMatch s "{0}" "H.out" before ",3]]]" (by decide) cert
  rw [h]
  cases q <;> decide +kernel

private def launchTail (q : Bool) : String :=
  if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
  else ":north[north17[base,lo[e,e:kH.out,3]]]"

private def sideText (side : Fin 4) (q : Bool) : String :=
  "c43-r1-" ++ ("BF" ++ toString side.val) ++ launchTail q

private theorem launch_header (q : Bool) (replacement : String) :
    (launchText q).replace "BF0" replacement =
      "c43-r1-" ++ replacement ++ launchTail q := by
  let s := launchText q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨7⟩ (by cases q <;> decide)
  let r : s.toSlice.Pos := s.toSlice.pos ⟨10⟩ (by cases q <;> decide)
  have cert : OneMatchCert s "BF0" "c43-r1-" (launchTail q) :=
    ⟨p, r, by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  exact replace_of_oneMatch s "BF0" replacement "c43-r1-" (launchTail q) (by decide) cert

private theorem side_noFup (side : Fin 4) (q : Bool) (replacement : String) :
    (sideText side q).replace "FUP0" replacement = sideText side q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · fin_cases side <;> cases q <;> decide
  · fin_cases side <;> cases q <;> decide +kernel

private theorem launch_template_lookup (q : Bool) :
    (if q then Tile.Construction.Family.SelectSpelling.oddTemplates else
                Tile.Construction.Family.SelectSpelling.evenTemplates)[5]? =
      some (1, false, launchTemplate q) := by
  cases q <;> decide +kernel

private theorem launch_station_lookup :
    Tile.Construction.Family.SelectSpelling.stationNames[1]? = some "H.out" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames,
      Tile.Construction.Family.SelectSpelling.stationStateNames]
  rw [Array.getElem?_map, Array.getElem?_append_left (by decide)]
  rfl

-- The source dictionary is accessed only through the two checked lookup lemmas.
attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
      Tile.Construction.Family.SelectSpelling.oddPrivate

/-- OUT's native template 5 at station 1 spells the source BF launch label. -/
theorem nativeSpell_launch (q : Bool) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? q (5, [1]) =
        some (spell (.bfLaunch q)) := by
  rw [spell_launch]
  simp only [Tile.Construction.Family.SelectSpelling.nativeSpell?, launch_template_lookup]
  simp only [Bool.false_eq_true, ↓reduceIte, launch_station_lookup]
  exact congrArg some (template_launch q)

/-- The two source renderers agree on the shared BF launch constructor for
all four sides and both parities. -/
theorem labelName_launch (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q) =
      Tile.Construction.Family.SelectSpelling.spell side (q, (5, [1])) := by
  simp only [Tile.Construction.Passes.Fan.String.labelName, spell_launch,
      Tile.Construction.Passes.Fan.String.sideSpell, launch_noFan,
    Tile.Construction.Family.SelectSpelling.spell, nativeSpell_launch, Option.getD_some,
    Tile.Construction.Family.SelectSpelling.sideSpell]
  simp only [launch_header]
  change sideText side q = (sideText side q).replace "FUP0" ("FUP" ++ toString side.val)
  exact (side_noFup side q _).symm

#print axioms nativeSpell_launch
#print axioms labelName_launch
end Tile.Construction.Passes.Fan.OutLauncherSpelling
