/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fan.OutGateString
import Tile.Construction.Passes.Fan.Receivers
import Tile.Construction.Select.LaunchHeadSep
import Tile.Construction.Select.KeyedSep
import Tile.Construction.Passes.Out.LaunchForkUniform
import Tile.Construction.Return.KeyedReturnLinks
import Tile.Construction.Odd.AlignHeaderAndEntry
import Tile.Construction.Orientation.Fan
import Tile.Construction.Orientation.SelectOccurrence
import Tile.Construction.Orientation.SelectSourceContact
import Tile.Construction.Orientation.SelectHeader
import Tile.Construction.Select.SpellInjProved
import Tile.Construction.Orientation.CertSelNativeProved

/-!
the source analysis residual conversion repair of the frozen d6c candidate.
Source pin: 7c54d2daa28616da12c3d03186a97e3ed9a4ff5a.
-/

set_option autoImplicit false


namespace Tile.Construction.Passes.Out.FanOutGateWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.OutGateString
open Tile.Construction.Labels.StringReplaceCertificate

private def readerText (q : Bool) : String :=
  if q then "c43-r1-BF0:north[north17[base,ln[o,o:kH.out,0]]]"
  else "c43-r1-BF0:north[north17[base,ln[e,e:kH.out,0]]]"

private def readerTemplate (q : Bool) : String :=
  if q then "c43-r1-BF0:north[north17[base,ln[o,o:k{0},0]]]"
  else "c43-r1-BF0:north[north17[base,ln[e,e:k{0},0]]]"

private theorem spell_reader (q : Bool) :
    Tile.Construction.Passes.Fan.Spelling.spell (.bfReaderStart q) = readerText q := by
  cases q <;> rfl

private theorem reader_template_lookup (q : Bool) :
    (if q then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[4]? =
        some (1, false, readerTemplate q) := by
  cases q <;>
    exact Tile.Construction.Return.KeyedReturnLinks.template_of_list _ _ _ rfl

private theorem out_station_lookup :
    Tile.Construction.Family.SelectSpelling.stationNames[1]? = some "H.out" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames,
    Tile.Construction.Family.SelectSpelling.stationStateNames]
  rw [Array.getElem?_map, Array.getElem?_append_left (by decide)]
  rfl

private theorem template_reader (q : Bool) :
    (readerTemplate q).replace "{0}" "H.out" = readerText q := by
  let s := readerTemplate q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨38⟩ (by cases q <;> decide)
  let r : s.toSlice.Pos := s.toSlice.pos ⟨41⟩ (by cases q <;> decide)
  let before := if q then "c43-r1-BF0:north[north17[base,ln[o,o:k"
    else "c43-r1-BF0:north[north17[base,ln[e,e:k"
  have cert : OneMatchCert s "{0}" before ",0]]]" :=
    ⟨p, r, by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  have h := replace_of_oneMatch s "{0}" "H.out" before ",0]]]"
    (by decide) cert
  rw [h]
  cases q <;> decide +kernel

attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
  Tile.Construction.Family.SelectSpelling.oddPrivate

theorem nativeSpell_readerStart (q : Bool) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? q (4, [1]) =
      some (Tile.Construction.Passes.Fan.Spelling.spell (.bfReaderStart q)) := by
  rw [spell_reader]
  simp only [Tile.Construction.Family.SelectSpelling.nativeSpell?, reader_template_lookup]
  simp only [Bool.false_eq_true, ↓reduceIte, out_station_lookup]
  exact congrArg some (template_reader q)

theorem labelName_readerStart_code (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfReaderStart q) =
      Tile.Construction.Family.SelectSpelling.spell side (q, (4, [1])) := by
  rw [Tile.Construction.Passes.Out.LaunchForkUniform.labelName_readerStart]
  simp only [Tile.Construction.Family.SelectSpelling.spell, nativeSpell_readerStart,
    Option.getD_some]

/-- Only the original side/parity selectors and the six faces of one LU
kind are unfolded; no rows, words or stock lists are traversed. -/
theorem nativeOutLU_faces (side : Fin 4) (q : Bool) :
    nativeOutLU side q = fun e =>
      if e = zm then some (5, [1])
      else if e = xp then some (4, [1])
      else none := by
  funext e
  rcases e with ⟨i, sg⟩
  fin_cases side <;> cases q <;> fin_cases i <;> cases sg <;> rfl

/-- Equality of the actual source launcher and installed OUT LU, including
its outgoing LN0 face and all four blank faces. -/
theorem sourceLauncher_eq_installedOutLU (side : Fin 4) (q : Bool) :
    sourceLauncher side q = installedOutLU side q := by
  unfold sourceLauncher installedOutLU
  rw [Tile.Construction.Passes.Out.LaunchForkUniform.frame_eq]
  apply congrArg (Tile.Construction.Frames.Frozen.tile
      (Tile.Construction.Passes.Fan.String.outerFrame side))
  funext e
  simp only [taggedOutLU, GlueLift.liftTile_apply, nativeOutLU_faces]
  by_cases hz : e = zm
  · subst e
    simp only [bfLauncherTile, if_true, Option.map_some]
    exact congrArg some (Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch side q)
  · by_cases hx : e = xp
    · subst e
      simp only [bfLauncherTile, if_neg hz, if_true, Option.map_some]
      exact congrArg some (labelName_readerStart_code side q)
    · simp only [bfLauncherTile, if_neg hz, if_neg hx, Option.map_none]

end Tile.Construction.Passes.Out.FanOutGateWhole

namespace Tile.Construction.Passes.Out.FanOutOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Labels.Inventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

def launchLabel (side : Fin 4) (q : Bool) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame side)
    (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q))

/-- Exact original BF launcher spelling, including its physical frame suffix. -/
theorem launchLabel_exact (side : Fin 4) (q : Bool) :
    launchLabel side q =
      "c43-r1-BF" ++ toString side.val ++
        (if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
         else ":north[north17[base,lo[e,e:kH.out,3]]]") ++
        Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame
            side) := by
  have hspell : Tile.Construction.Passes.Fan.Spelling.spell (.bfLaunch q) =
      "c43-r1-" ++ ("BF0" ++
        (if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
         else ":north[north17[base,lo[e,e:kH.out,3]]]")) := by
    cases q <;> decide
  have htail :
      (if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
       else ":north[north17[base,lo[e,e:kH.out,3]]]") ∈
        Tile.Construction.Labels.BFNamespaceCensus.bfTails := by
    cases q <;> decide
  unfold launchLabel Tile.Construction.Frames.Frozen.label
      Tile.Construction.Passes.Fan.String.labelName
  rw [hspell, Tile.Construction.Labels.BFNamespaceCensus.fan_side_bf side _ htail]

theorem launch_digit (side : Fin 4) (q : Bool) :
    Tile.Construction.Labels.SelExhaustion.DigitBF side (launchLabel side q) := by
  refine ⟨(if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
    else ":north[north17[base,lo[e,e:kH.out,3]]]") ++
      Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame side),
          ?_⟩
  simpa only [Tile.Construction.Labels.SelExhaustion.bfStem, String.append_assoc] using
    launchLabel_exact side q

/-- Exact typed source exclusions from the installed FAN ownFamily. -/
theorem own_no_launch_zm (q : Bool) (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (ht : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    t zm ≠ some (.bfLaunch q) := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
  rcases ht with hs | hr
  · exact Tile.Construction.Passes.Fan.StructuralLaunchStation.stationFamily_noLaunch q t hs
  · exact Tile.Construction.Passes.Fan.StructuralRouteRoles.routeRoleFamily_noLaunch_zm q t hr

/-- Keep the original physical FAN tile while inverting its actual generator. -/
theorem fan_no_launch_zm (side sourceSide : Fin 4) (q : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (.fan sourceSide)).stock) :
    u zm ≠ some (launchLabel side q) := by
  intro face
  obtain ⟨t, ht, rfl⟩ := Tile.Construction.Orientation.Fan.mem_fan_stock sourceSide u hu
  unfold Tile.Construction.Orientation.Fan.fanTile at face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  have hz : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Fan.String.outerFrame
          sourceSide).val)).symm zm = zm := by
    fin_cases sourceSide <;> rfl
  rw [hz, GlueLift.liftTile_apply, Option.map_map] at face
  obtain ⟨g, hg, hgl⟩ := Option.map_eq_some_iff.mp face
  change Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame
      sourceSide)
      (Tile.Construction.Passes.Fan.String.labelName sourceSide g) =
    Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame side)
      (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q)) at hgl
  obtain ⟨rfl, rfl⟩ := Tile.Construction.Orientation.Fan.framed_inj hgl
  exact own_no_launch_zm q t ht hg

/-- Exact same U* receiver, exact original CBP side.
ForeignBF is too coarse to exclude H.out and is not used for that step. -/
theorem star_owning (side : Fin 4) (q : Bool) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (launchLabel side q)) :
    u ∈ (Tile.Construction.Family.Select.physicalFamily side).stock := by
  have hbf : Tile.Construction.Labels.BFNamespaceCensus.BFNs (launchLabel side q) :=
    (launch_digit side q).BFNs
  have member := Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock, face⟩
  have old := Tile.Construction.Tower.StarTransfer.bfns_star_fibre_subset_seam
    zm (launchLabel side q) hbf member
  have fibre := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
    zm (some (launchLabel side q))
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF
      j p zm (launchLabel side q) h hbf)
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF
      j p zm (launchLabel side q) h hbf)
  rw [fibre] at old
  obtain ⟨oldstock, oldface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp old
  obtain ⟨f, hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp oldstock
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hf
  have hface : (r5Inventory.family f).gen i zm =
      some (launchLabel side q) := by
    simpa only [hi] using oldface
  by_cases hc : ∃ k : Fin 4, f = .cbp k
  · obtain ⟨k, rfl⟩ := hc
    rcases Tile.Construction.Labels.SelExhaustion.cbp_face_class
      Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced
      k i zm (launchLabel side q) hface with hd | hs
    · have hk : k = side := Tile.Construction.Labels.SelExhaustion.DigitBF.inj hd
        (launch_digit side q)
      subst k
      simpa only [r5Inventory, PartialCatalog.finalInventory,
        PartialCatalog.family, partialCatalog, Option.get] using hf
    · exact (hs.not_BFNs hbf).elim
  have hc' : ∀ k : Fin 4, f ≠ .cbp k := fun k h => hc ⟨k, h⟩
  by_cases hb : ∃ k : Fin 4, f = .bgate k
  · obtain ⟨k, rfl⟩ := hb
    exfalso
    exact (show zm ≠ zp by decide)
      (Tile.Construction.Labels.BFNamespaceCensus.bgate_dir k i zm (launchLabel side q) hface hbf)
  have hb' : ∀ k : Fin 4, f ≠ .bgate k := fun k h => hb ⟨k, h⟩
  by_cases hbs : ∃ s o : Fin 4, f = .bgateSide s o
  · obtain ⟨s, o, rfl⟩ := hbs
    have he : zm ≠ Tile.Construction.Frames.FrozenBgateSides.inputDir s o := by
      unfold Tile.Construction.Frames.FrozenBgateSides.inputDir
      generalize Tile.Construction.Frames.FrozenBgateSides.totalFrame s o = k
      fin_cases k <;> decide
    exfalso
    exact (show zm ≠ zp by decide)
      (Tile.Construction.Labels.BFNamespaceCensus.bgateSide_dir s o i zm
        (launchLabel side q) hface he hbf)
  have hbs' : ∀ s o : Fin 4, f ≠ .bgateSide s o := fun s o h => hbs ⟨s, o, h⟩
  by_cases ho : ∃ k : Fin 4, f = .originGate k
  · obtain ⟨k, rfl⟩ := ho
    change (Tile.Construction.Family.OriginE.gate k).gen i zm = some (launchLabel side q) at hface
    have hm : (Tile.Construction.Family.OriginE.gate k).gen i ∈
        (Tile.Construction.Family.OriginE.gate k).stock :=
      Tile.Construction.Family.Family.gen_mem_stock _ i
    have heq : (Tile.Construction.Family.OriginE.gate k).gen i =
        Tile.Construction.Family.OriginE.gateTile k := by
      simpa only [Tile.Construction.Family.OriginE.gate,
          Tile.Construction.Family.Family.stock_ofList,
        List.mem_toFinset, List.mem_singleton] using hm
    rw [heq] at hface
    exfalso
    exact (show zm ≠ zp by decide)
      (Tile.Construction.Labels.BFNamespaceCensus.originGate_dir k zm
        (launchLabel side q) hface hbf)
  have ho' : ∀ k : Fin 4, f ≠ .originGate k := fun k h => ho ⟨k, h⟩
  by_cases hfan : ∃ s : Fin 4, f = .fan s
  · obtain ⟨s, rfl⟩ := hfan
    exact (fan_no_launch_zm side s q u hf oldface).elim
  have hfan' : ∀ s : Fin 4, f ≠ .fan s := fun s h => hfan ⟨s, h⟩
  exact (Tile.Construction.Labels.BFNamespaceCensus.no_bf_outside
    Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
    Tile.Construction.Family.CodebookPremisesProved.retCodebookBF f hc' hb' hbs' ho' hfan'
      i zm (launchLabel side q) hface hbf).elim

end Tile.Construction.Passes.Out.FanOutOwner

namespace Tile.Construction.Passes.Out.FanOutEven

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.Construction.Select.Select
open Tile.Construction.Labels.SelExhaustion (tab σk)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)
open Tile.Construction.Select.Fibres (StockLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  simpa only [Tile.Construction.Orientation.CertSelNativeProved.tab_data] using (tab side).base.wf

/-- This is the one source LU kind with its source-state parameter symbolic. -/
theorem even_lu_zm (side : Fin 4) (s : Nat) :
    (Tile.Construction.Family.Select.evenData side).luTile s Tile.Construction.Select.Select.zm =
        some (5, [s]) := by
  have hk := Tile.Construction.Orientation.SelectHeader.source_header_kind side
  rw [Tile.Construction.Orientation.CertSelNativeProved.tab_data] at hk
  change ((Tile.Construction.Family.Select.evenData side).tile
      (Tile.Construction.Family.Select.evenData side).luKind
    ⟨s, false, false, 0⟩) Tile.Construction.Select.Select.zm = _
  rw [hk]
  rfl

/-- A numerical launch receiver is the same complete source LU.
The old launch_zm/extra_launch facts retain the actual slot or extra. -/
theorem even_numeric_launch1_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock)
    (face : t Tile.Construction.Select.Select.zm = some (5, [1])) :
    t = (Tile.Construction.Family.Select.evenData side).luTile 1 := by
  let D := Tile.Construction.Family.Select.evenData side
  have hw : D.WF := even_wf side
  rcases (Tile.Construction.Orientation.SelectOccurrence.stock_coverage D t).mp ht with
      ⟨o, rfl⟩ | he
  · have hclass : Tile.Construction.Select.ShapeFacts.cls o.slot.2.1
      Tile.Construction.Select.Select.zm = some 5 := by
      simpa only [Tile.Construction.Select.Confine.canon_five] using
        (Tile.Construction.Orientation.SelectSourceContact.class_of_tile_face
          D o.slot.2.1 o.row Tile.Construction.Select.Select.zm (5, [1]) face)
    have hj : o.index = 0 :=
      (Tile.Construction.Select.ShapeIdx.launch_zm side o.slot_at hclass).1
    have hfirst := hw.head o.row.b o.row.bp
    rw [List.head?_eq_getElem?] at hfirst
    change (D.slots o.row.b o.row.bp)[0]? =
      some (Tile.Construction.Select.Select.pos (-1) 1 1, D.luKind, Mode.plain) at hfirst
    have hslot : o.slot = (Tile.Construction.Select.Select.pos (-1) 1 1, D.luKind, Mode.plain) := by
      have h := o.slot_at
      rw [hj, hfirst] at h
      exact (Option.some.inj h).symm
    have heq : o.sourceTile = D.luTile o.row.s := by
      change D.tile o.slot.2.1 o.row = _
      rw [hslot]
      exact hw.tile_lu o.row
    rw [heq, even_lu_zm] at face
    have hs : o.row.s = 1 := by
      simpa only [Option.some.injEq, Prod.mk.injEq, true_and,
        List.cons.injEq, and_true] using face
    rw [heq, hs]
  · have hno := (Tile.Construction.Select.ShapeIdx.extra_launch side t he).2.1
    apply False.elim
    apply hno
    simp only [face, Option.map_some, Tile.Construction.Select.Confine.canon_five]

theorem even_launch1_stockLabel (side : Fin 4) : StockLabel side (5, [1]) := by
  refine ⟨(Tile.Construction.Family.Select.evenData side).luTile 1,
    (even_wf side).luTile_mem 1 ?_, Tile.Construction.Select.Select.zm, even_lu_zm side 1⟩
  have h := Tile.Construction.Select.SeamReification.evenData_three side
  omega

theorem launch1_noOddKeyed (side : Fin 4) :
    Tile.Construction.Select.Confine.NoOddKeyed side Tile.Construction.Select.Select.zp
        (5, [1]) := by
  constructor
  · intro t ht l hl
    obtain ⟨_, v, hv⟩ := Tile.Construction.Select.StoreSpelling.stock_validP true _
      (Tile.Construction.Select.StaticProved.oddData_stockCheck side) l ⟨t, ht, _, hl⟩
    exact Tile.Construction.Select.StoreSpelling.launch_noOdd side 1 (by decide) (by decide) l v hv
  · intro parity key p
    exact Tile.Construction.Select.StoreSpelling.launch_noKeyed side 1 (by decide) (by decide)
      parity key p

/-- Full physical-family inverse. Ownership will be derived by star_owning. -/
theorem even_owned_inv (side : Fin 4) (u : PhysicalTile 3 String)
    (own : u ∈ (Tile.Construction.Family.Select.physicalFamily side).stock)
    (face : u Tile.Checker.TreeStock.zm = some (launchLabel side false)) :
    u = Tile.Construction.Passes.Fan.OutGateString.installedOutLU side false := by
  have hz : (σk side Tile.Construction.Select.Select.zp).opposite = Tile.Checker.TreeStock.zm := by
    fin_cases side <;> rfl
  have hlab : launchLabel side false = Tile.Construction.Select.Fibres.rlab side (5, [1]) := by
    unfold launchLabel Tile.Construction.Select.Fibres.rlab
    rw [← Tile.Construction.Passes.Out.LaunchForkUniform.frame_eq,
        Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch]
  have hface : u (σk side Tile.Construction.Select.Select.zp).opposite =
      some (Tile.Construction.Select.Fibres.rlab side (5, [1])) := by
    simpa only [hz, hlab] using face
  rcases Tile.Construction.Select.Confine.receiver_cbp side
      (Tile.Construction.Select.SpellInjProved.h1 side)
      (5, [1]) (even_launch1_stockLabel side) Tile.Construction.Select.Select.zp u own hface with
      ⟨t, ht, l, hf, hc, hv, hu⟩ | hn
  · have hc5 : l.1 = 5 := Tile.Construction.Select.Confine.canon_eq_five
      (by simpa only [Tile.Construction.Select.Confine.canon_five] using hc)
    have hl : l = (5, [1]) := Prod.ext hc5 hv
    have ht1 : t Tile.Construction.Select.Select.zm = some (5, [1]) := by
      change t Tile.Construction.Select.Select.zm = some l at hf
      simpa only [hl] using hf
    have htile := even_numeric_launch1_inv side t ht ht1
    rw [hu, htile]
    exact Tile.Construction.Labels.SelExhaustion.render_eq side
        ((Tile.Construction.Family.Select.evenData side).luTile 1)
  · exact (hn (launch1_noOddKeyed side)).elim

end Tile.Construction.Passes.Out.FanOutEven

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling
open Tile.Construction.Select.Select
open Tile.Construction.Odd.AlignSourceInverse

/-- One original header lookup; the inverse below keeps arbitrary states symbolic. -/
theorem stationNames_out :
    stationNames[1]? = some "H.out" := by
  simp only [stationNames, stationStateNames]
  rw [Array.getElem?_map, Array.getElem?_append_left (by decide)]
  rfl

theorem odd_out_exact (side : Fin 4) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (oddLaunchHead ++ ("H.out" ++ ",3]]]"))) := by
  have hs : 1 < stationNames.size := by rw [stationNames_size]; omega
  have hn : stationNames[1]'hs = "H.out" := by
    have h := stationNames_out
    rw [Array.getElem?_eq_getElem hs] at h
    exact Option.some.inj h
  rw [Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch,
    odd_launch_exact side 1 hs, hn]

theorem odd_class5_out_inv (side : Fin 4) (l : Label) (v : String)
    (hc : l.1 = 5) (hv : nativeSpell? true l = some v)
    (h : spell side (true, l) =
      Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)) :
    l = (5, [1]) := by
  have ht : (if true then oddTemplates else evenTemplates)[l.1]? =
      some (1, false, ("c43-r1-BF0" ++ oddLaunchHead) ++
        ("{0}" ++ ",3]]]")) := by
    change oddTemplates[l.1]? = _
    simpa only [hc] using odd_template_five
  obtain ⟨a, ha, hl, rfl⟩ :=
    nativeSpell_one_inv_station true l _ v ht hv
  have hs : spell side (true, l) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (oddLaunchHead ++ (stationNames[a] ++ ",3]]]"))) := by
    unfold spell
    rw [hv, Option.getD_some]
    exact spell_one_exact side oddLaunchHead ",3]]]" _ (by decide) (by decide)
      (stationName_noB a ha) (by decide) (by decide)
  rw [hs, odd_out_exact] at h
  simp only [String.append_right_inj, String.append_left_inj] at h
  have ha1 : a = 1 :=
    Tile.Construction.Orientation.CertSelNativeProved.stationNames_out' a _
      (Array.getElem?_eq_getElem ha) (congrArg String.toList h)
  exact Prod.ext hc (by simpa only [ha1] using hl)

theorem head_ne_odd_out (side : Fin 4)
    (Q : List Char) (hQ : Q ∈ oddZmHeads) (R : String) :
    "c43-r1-" ++ ("BF" ++ toString side.val) ++ String.ofList Q ++ R ≠
      Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true) := by
  intro h
  rw [odd_out_exact] at h
  have hl := congrArg String.toList h
  simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
  obtain ⟨h1, h2⟩ := oddZmHeads_sep Q hQ
  exact prefix_contra (List.append_cancel_left
    (List.append_cancel_left (List.append_cancel_left hl))) h1 h2

/-- Convert a fixed true array branch before specializing either array. -/
private theorem array_lookup_true {α : Type} (a b : Array α)
    (i : Nat) (v : α) (h : a[i]? = some v) :
    (if true then a else b)[i]? = some v := by
  change a[i]? = some v
  exact h

/-- Invert the original compiled template matcher on an arbitrary optional
entry. Only Option and Prod constructors are reduced. -/
private theorem separated_entry_lookup
    (heads : List (List Char)) (entry : Option (Nat × Bool × String))
    (hs : Tile.Construction.Odd.AlignSourceInverse.separatedZmB.match_1
      (fun _ : Option (Nat × Bool × String) => Bool) entry
      (fun _ => false)
      (fun _ _ T => headListOK heads T.toList) = true) :
    ∃ ar km T, entry = some (ar, km, T) ∧
      headListOK heads T.toList = true := by
  cases entry with
  | none => cases hs
  | some value =>
      obtain ⟨ar, km, T⟩ := value
      exact ⟨ar, km, T, rfl, hs⟩

/-- Invert the original compiled face matcher before supplying any source
lookup. The face and its selector list are the original source types. -/
private theorem separated_face_lookup
    (lookup : Nat → Option (Nat × Bool × String))
    (heads : List (List Char)) (face : Tile.Construction.Select.Select.Face)
    (hs : Tile.Construction.Odd.AlignSourceInverse.separatedZmB.match_3
      (fun _ : Tile.Construction.Select.Select.Face => Bool) face
      (fun _ => true)
      (fun k _ =>
        Tile.Construction.Odd.AlignSourceInverse.separatedZmB.match_1
          (fun _ : Option (Nat × Bool × String) => Bool) (lookup k)
          (fun _ => false)
          (fun _ _ T => headListOK heads T.toList)) = true)
    (c : Nat) (a : List Tile.Construction.Select.Select.Sel) (hf : face = some (c, a)) :
    ∃ ar km T, lookup c = some (ar, km, T) ∧
      headListOK heads T.toList = true := by
  subst face
  exact separated_entry_lookup heads (lookup c) hs

/-- Classify the exact original slot from its actual -z face. -/
theorem odd_slot_of_out_spell (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (l : Label)
    (hl : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r
        Tile.Construction.Select.Select.zm = some l)
    (v : String) (hv : nativeSpell? true l = some v)
    (hspell : spell side (true, l) =
      Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)) :
    x.2.1 = (Tile.Construction.Family.Select.oddData side).luKind := by
  cases hs : separatedZmB x.2.1 with
  | false =>
      have hm : x ∈ ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).filter
          (fun y => !separatedZmB y.2.1) :=
        List.mem_filter.mpr ⟨hx, by rw [hs]; rfl⟩
      rw [odd_launch_source_filter] at hm
      exact congrArg (fun y : Slot => y.2.1) (List.mem_singleton.mp hm)
  | true =>
      exfalso
      change (x.2.1.face Tile.Construction.Select.Select.zm).map
        (fun f => (f.1, f.2.map
          (evalSel (Tile.Construction.Family.Select.oddData side).elbow.keyOf r))) = some l at hl
      obtain ⟨⟨c, A⟩, hf, he⟩ := Option.map_eq_some_iff.mp hl
      have hc : c = l.1 := congrArg Prod.fst he
      unfold separatedZmB at hs
      obtain ⟨ar, km, T, ht, hhead⟩ :=
        separated_face_lookup (fun k => oddTemplates[k]?) oddZmHeads
          (x.2.1.face Tile.Construction.Select.Select.zm) hs c A hf
      obtain ⟨Q, hQ, R, hR⟩ := headListOK_spec (s := T) rfl hhead
      have hlookup : (if true then oddTemplates else evenTemplates)[l.1]? =
          some (ar, km, "c43-r1-BF0" ++ String.ofList Q ++ R) := by
        have ht' : oddTemplates[l.1]? =
            some (ar, km, "c43-r1-BF0" ++ String.ofList Q ++ R) := by
          rw [← hc, ← hR]
          exact ht
        exact array_lookup_true oddTemplates evenTemplates l.1 _ ht'
      obtain ⟨R', hR'⟩ :=
        spell_head_some true side l (String.ofList Q) R ar km
          hlookup (oddZmHeads_noB Q hQ) v hv
      exact head_ne_odd_out side Q hQ R' (hR'.symm.trans hspell)

/-- Recover every face of the same native source tile. -/
theorem odd_out_source_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) (l : Label)
    (hl : t zm = some l)
    (hspell : spell side (true, l) =
      Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)) :
    t = (Tile.Construction.Family.Select.oddData side).luTile 1 := by
  obtain ⟨v, hv⟩ := odd_stock_spell_valid side t ht l hl
  rcases ((Tile.Construction.Family.Select.oddData side).elbow.mem_stock t).mp ht with
      ⟨r, _hr, x, hx, rfl⟩ | he
  · have hk := odd_slot_of_out_spell side r x hx l hl v hv hspell
    have hl5 : l = (5, [r.s]) := by
      rw [hk] at hl
      exact Option.some.inj (hl.symm.trans (odd_lu_zm side r))
    have hl1 := odd_class5_out_inv side l v (congrArg Prod.fst hl5) hv hspell
    have hs : r.s = 1 := by
      have heq := congrArg (fun L : Label => L.2) (hl5.symm.trans hl1)
      simpa only [List.cons.injEq, and_true] using heq
    rw [hk]
    change (Tile.Construction.Family.Select.oddData side).tile
      (Tile.Construction.Family.Select.oddData side).luKind r = _
    rw [(odd_wf side).tile_lu r, hs]
  · have hm : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.extras.filter
        (fun u => (u zm).isSome) :=
      List.mem_filter.mpr ⟨he, by rw [hl]; rfl⟩
    rw [odd_extras_zm_filter] at hm
    exact False.elim (List.not_mem_nil hm)

theorem render_out_lu (side : Fin 4) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true
        ((Tile.Construction.Family.Select.oddData side).luTile 1) =
      Tile.Construction.Passes.Fan.OutGateString.installedOutLU side true := by
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      side)
      (GlueLift.liftTile (fun l => spell side (true, l))
        ((Tile.Construction.Family.Select.oddData side).luTile 1)) =
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (spell side)
        (GlueLift.liftTile (fun l => (true, l))
          ((Tile.Construction.Family.Select.oddData side).luTile 1)))
  apply congrArg (Tile.Construction.Frames.Frozen.tile
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side))
  funext e
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem odd_out_rendered_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (hf : Tile.Construction.Native.SelectClassifier.renderSelect side true t zm =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)))) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true t =
      Tile.Construction.Passes.Fan.OutGateString.installedOutLU side true := by
  change Tile.Construction.Native.SelectClassifier.renderSelect side true t
    Tile.Construction.Family.SelectKeyedRoute.zm = _ at hf
  unfold Tile.Construction.Native.SelectClassifier.renderSelect at hf
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Odd.AlignInventory.frame_zm,
    GlueLift.liftTile_apply] at hf
  simp only [Option.map_map] at hf
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hf
  have hs := Tile.Construction.Frames.Frozen.label_injective
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) he
  rw [odd_out_source_inv side t ht l hl hs]
  exact render_out_lu side

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker
open Tile.Construction.Select.Select
open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

theorem odd_out_launch_exact (side : Fin 4) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true) =
      "c43-r1-" ++ ("BF" ++ toString side.val) ++ oddLaunchHead ++
        ",o:kH.out,3]]]" := by
  rw [Tile.Construction.Passes.Out.FanOutOddInverse.odd_out_exact]
  simp only [Tile.Construction.Odd.AlignSourceInverse.oddLaunchHead,
    oddLaunchHead, String.append_assoc] <;> rfl

theorem valid_even_spell_ne_odd_out (side : Fin 4) (l : Label)
    (ht : ∃ value, evenTemplates[l.1]? = some value)
    (hv : ∃ value, nativeSpell? false l = some value) :
    spell side (false, l) ≠ Tile.Construction.Passes.Fan.String.labelName side
        (.bfLaunch true) := by
  intro heq
  obtain ⟨⟨ar, km, template⟩, htemplate⟩ := ht
  obtain ⟨value, hvalue⟩ := hv
  obtain ⟨Q, R, hQ, hsep, htext⟩ :=
    even_template_separating_head l.1 ar km template htemplate
  subst template
  obtain ⟨R', hspell⟩ := spell_head_some false side l Q R ar km
    (by simpa only [Bool.false_eq_true, if_false] using htemplate) hQ value hvalue
  have hchars := congrArg String.toList
    (hspell.symm.trans (heq.trans (odd_out_launch_exact side)))
  simp only [String.toList_append, List.append_assoc] at hchars
  have htail : Q.toList ++ R'.toList =
      oddLaunchHead.toList ++ (",o:kH.out,3]]]" : String).toList :=
    List.append_cancel_left
      (List.append_cancel_left (List.append_cancel_left hchars))
  exact prefix_contra htail hsep.1 hsep.2

theorem even_stock_face_ne_odd_out (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock)
    (e : Direction 3) (l : Label) (hface : t e = some l) :
    spell side (false, l) ≠ Tile.Construction.Passes.Fan.String.labelName side
        (.bfLaunch true) := by
  obtain ⟨htemplate, hspell⟩ := stock_valid (Tile.Construction.Family.Select.evenData side)
    (even_stock_valid side) l ⟨t, ht, e, hface⟩
  exact valid_even_spell_ne_odd_out side l htemplate hspell

theorem even_stock_zm_ne_odd_out (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock) :
    (t Tile.Construction.Family.SelectKeyedRoute.zm).map (fun l => spell side (false, l)) ≠
      some (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)) := by
  intro h
  obtain ⟨l, hface, hspell⟩ := Option.map_eq_some_iff.mp h
  exact even_stock_face_ne_odd_out side t ht _ l hface hspell

end Tile.Construction.Passes.Out.EvenAlignExclusion

namespace Tile.Construction.Passes.Out.FanOutOddKeyed

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.SelectKeyedRoute

/-- Unchanged symbolic Port-constructor body from the checked OddAlign private
helper. All port indices remain arbitrary. -/
theorem nonlaunch_prefix (side : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (h : p ≠ .launch) :
    (∃ rest, spell side parity key p = ("c43-r1-BF" ++ toString side.val ++ ":e") ++ rest) ∨
    (∃ rest, spell side parity key p = ("c43-r1-BF" ++ toString side.val ++ ":r") ++ rest) := by
  cases p with
  | launch => exact (h rfl).elim
  | tailEdge i =>
    left
    refine ⟨s!"dge[tail,{parityName parity},{i.val}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[tail,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[tail,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[tail," = ":edge[tail," by decide,
      show (":e" : String) ++ "dge[tail," = ":edge[tail," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | lowerEdge phase i =>
    left
    refine ⟨s!"dge[lower,{parityName parity},{phaseName phase},{i.val}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[lower,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[lower,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[lower," = ":edge[lower," by decide,
      show (":e" : String) ++ "dge[lower," = ":edge[lower," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | westEdge i =>
    left
    refine ⟨s!"dge[west,{parityName parity},{i.val}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[west,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[west,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[west," = ":edge[west," by decide,
      show (":e" : String) ++ "dge[west," = ":edge[west," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | headEdge i =>
    left
    refine ⟨s!"dge[head,{parityName parity},{i.val}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[head,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[head,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[head," = ":edge[head," by decide,
      show (":e" : String) ++ "dge[head," = ":edge[head," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | tailFork =>
    right
    refine ⟨s!"eset-tail-fork[{parityName parity}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-tail-fork["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-tail-fork["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-tail-fork[" = ":reset-tail-fork[" by decide,
      show (":r" : String) ++ "eset-tail-fork[" = ":reset-tail-fork[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetLower phase =>
    right
    refine ⟨s!"eset-lower[{parityName parity},{phaseName phase}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-lower["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-lower["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-lower[" = ":reset-lower[" by decide,
      show (":r" : String) ++ "eset-lower[" = ":reset-lower[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetWestIn =>
    right
    refine ⟨s!"eset-west-in[{parityName parity}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-west-in["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-west-in["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-west-in[" = ":reset-west-in[" by decide,
      show (":r" : String) ++ "eset-west-in[" = ":reset-west-in[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetArrive =>
    right
    refine ⟨s!"eset-arrive[{parityName parity}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-arrive["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-arrive["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-arrive[" = ":reset-arrive[" by decide,
      show (":r" : String) ++ "eset-arrive[" = ":reset-arrive[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetUpper =>
    right
    refine ⟨s!"eset-upper[{parityName parity}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-upper["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-upper["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-upper[" = ":reset-upper[" by decide,
      show (":r" : String) ++ "eset-upper[" = ":reset-upper[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl

theorem char_append (s t : String) (i : Nat) (c : Char)
    (h : s.toList[i]? = some c) : (s ++ t).toList[i]? = some c := by
  have hi : i < s.toList.length := (List.getElem?_eq_some_iff.mp h).1
  rw [String.toList_append, List.getElem?_append_left hi]
  exact h

theorem spell_eq_out_port (side : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (h : spell side parity key p =
      Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)) : p = .launch := by
  by_contra hn
  have ha : (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)).toList[11]? =
      some 'n' := by
    rw [Tile.Construction.Passes.Out.FanOutOddInverse.odd_out_exact]
    fin_cases side <;> rfl
  rcases nonlaunch_prefix side parity key p hn with ⟨rest, hp⟩ | ⟨rest, hp⟩
  · have he : (spell side parity key p).toList[11]? = some 'e' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at he
    cases he
  · have hr : (spell side parity key p).toList[11]? = some 'r' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at hr
    cases hr

theorem keyed_out_impossible (side : Fin 4) (i : Index) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (sourceTile side i) zm ≠
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true))) := by
  intro h
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Odd.AlignInventory.frame_zm]
      at h
  change ((sourceTile side i) zm).map (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) =
    (some (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true))).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)) at h
  have hsource := Option.map_injective
    (Tile.Construction.Frames.Frozen.label_injective
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hsource
  have hport := spell_eq_out_port side i.parity i.key p he
  subst p
  have hdir := sourceFaces_portFace i.role zm .launch hp
  exact (show zm ≠ zp from by decide) hdir

end Tile.Construction.Passes.Out.FanOutOddKeyed

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

/-- Physical ownership is a derived intermediate of the whole-U* theorem. -/
theorem odd_owned_inv (side : Fin 4) (t : PhysicalTile 3 String)
    (own : t ∈ (Tile.Construction.Family.Select.physicalFamily side).stock)
    (face : t zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fan.String.outerFrame side)
      (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)))) :
    t = Tile.Construction.Passes.Fan.OutGateString.installedOutLU side true := by
  have hframe : Tile.Construction.Passes.Fan.String.outerFrame side =
      Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
    fin_cases side <;> rfl
  rw [hframe] at face
  rcases Tile.Construction.Native.SelectClassifier.physical_source_inv side t own with
      ⟨odd, source, hsource, rfl⟩ | ⟨i, rfl⟩
  · cases odd with
    | false =>
        exfalso
        change source ∈ (Tile.Construction.Family.Select.evenData side).stock at hsource
        change Tile.Construction.Native.SelectClassifier.renderSelect side false source
          Tile.Construction.Family.SelectKeyedRoute.zm = _ at face
        unfold Tile.Construction.Native.SelectClassifier.renderSelect at face
        rw [Tile.Construction.Frames.Frozen.tile_apply,
            Tile.Construction.Odd.AlignInventory.frame_zm,
          GlueLift.liftTile_apply] at face
        change ((source zm).map
            (fun l => Tile.Construction.Family.SelectSpelling.spell side (false, l))).map
              (Tile.Construction.Frames.Frozen.label
                  (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) =
          (some (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true))).map
            (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
                side)) at face
        have h := Option.map_injective
          (Tile.Construction.Frames.Frozen.label_injective
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) face
        exact EvenAlignExclusion.even_stock_zm_ne_odd_out side source hsource h
    | true =>
        exact odd_out_rendered_inv side source hsource face
  · exact (Tile.Construction.Passes.Out.FanOutOddKeyed.keyed_out_impossible side i face).elim

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.FanOutWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The requested whole-U* inverse. The actual receiver and actual incoming
-z face are retained; source ownership and parity are derived internally. -/
theorem star_launcher_receiver (side : Fin 4) (q : Bool)
    (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fan.String.outerFrame side)
      (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q)))) :
    u = Tile.Construction.Passes.Fan.OutGateString.installedOutLU side q := by
  have own := Tile.Construction.Passes.Out.FanOutOwner.star_owning side q u stock face
  cases q with
  | false => exact Tile.Construction.Passes.Out.FanOutEven.even_owned_inv side u own face
  | true => exact Tile.Construction.Passes.Out.FanOutOddInverse.odd_owned_inv side u own face

/-- A positive contact on the gate's actual output fixes the entire actual
child. This remains a physical seam theorem, not raw registration. -/
theorem gate_output_receiver (side : Fin 4) (p : Bool)
    (bay : Tile.Construction.Passes.Fan.Core.Bay) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Fan.OutGateString.installedGate side p bay) u zp) :
    u = Tile.Construction.Passes.Fan.OutGateString.installedOutLU side (!p) := by
  obtain ⟨L, hgate, hu⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  have hout : Tile.Construction.Passes.Fan.OutGateString.installedGate side p bay zp =
      some (launchLabel side (!p)) :=
    (Tile.Construction.Passes.Fan.OutGateString.gate_launcher_string_bond side p bay).trans
      (Tile.Construction.Passes.Fan.OutGateString.sourceLauncher_zm_code side (!p))
  have hL : L = launchLabel side (!p) :=
    Option.some.inj (hgate.symm.trans hout)
  change u Tile.Checker.TreeStock.zm = some L at hu
  apply star_launcher_receiver side (!p) u stock
  change u zm = some (launchLabel side (!p))
  simpa only [hL] using hu

end Tile.Construction.Passes.Out.FanOutWhole

#check @Tile.Construction.Passes.Out.FanOutGateWhole.sourceLauncher_eq_installedOutLU
#print axioms Tile.Construction.Passes.Out.FanOutGateWhole.sourceLauncher_eq_installedOutLU
#check @Tile.Construction.Passes.Out.FanOutOwner.star_owning
#print axioms Tile.Construction.Passes.Out.FanOutOwner.star_owning
#check @Tile.Construction.Passes.Out.FanOutWhole.star_launcher_receiver
#print axioms Tile.Construction.Passes.Out.FanOutWhole.star_launcher_receiver
#check @Tile.Construction.Passes.Out.FanOutWhole.gate_output_receiver
#print axioms Tile.Construction.Passes.Out.FanOutWhole.gate_output_receiver
