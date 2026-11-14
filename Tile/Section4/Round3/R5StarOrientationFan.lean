/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFanOrientation
import Tile.Section4.Round3.R5StarFanSpellInj
import Tile.Section4.Round3.R5StarOrientationFup
import Tile.Section4.Round3.R5StarFanLinks
import Tile.Section4.Round3.OwnedFrame
import Tile.Section4.U4.FanStructuralOpenFaces

/-!
# Orientation cone, FAN: the installed FAN family of every side

A block of the cone `Src` of `R5StarOrientationCone` (field `orientation`): every tile of the
installed FAN family `FanString.family s` of every side `s`, i.e. every typed tile `t` of
`FanString.ownFamily` renamed by `FanString.labelName s` and framed by `FanString.outerFrame s`
(`fanTile s t`).  Its input is the typed receiving face `R5StarFanOrientation.input t`, turned by
the frame.

`fan_case`: every positive bond of a FAN tile with a U* tile is on its input, or the partner is a
FAN tile of the same side on its input, or the partner receives the framed BF launch label of the
gate (`BFChild`, the only child outside the block).  Route:

* the bond label is the framed side spelling of a typed label `g` on the typed face `d`;
* a FAN-token label (`c43-r1-FAN<s>`) is presented only by FUP and FAN tiles
  (`R5StarFNs.fanNs_owner`);
  - a FAN partner: the framed spelling determines side and label (`framed_inj`, through
    `R5StarFanSpellInj.labelName_injective`), and the typed closure
    `R5StarFanOrientation.own_closure` gives the partner's input;
  - a FUP partner: its FAN-token labels are the two framed launch labels, which are the framed
    FAN header labels `lo q header 3` (`R5StarFanLinks.HeaderLabel.fan_header_label`); in a FAN
    tile these sit only on `zm` (`own_shared`), their receiving face, so `d` is the input;
* a BF-token label: only the gate's `bfLaunch` on its output (`own_shared`): `BFChild`.

`fanChild_src` resolves the FAN child of the FUP block (`R5StarOrientationFup.FanChild`): the FAN
tile receiving a FUP launch label is a source of this block on that face.  `hinOK`: byte `7` of
every FAN label is `F` or `B`, so no input carries a port label.

No `sorry`, `axiom` or `native_decide`; no stock or label list is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationFan

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.Round3.OwnedCore (HeadIn)
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock nonblank)
open OwnedFrame (turnJ turnJ_opp tile_face)
open R5StarFanSpellWord (fanTok bfTok)
open R5StarFanSpellInj (Apart apart_ne labelName_injective)

attribute [local irreducible] P5SeamRepair.r5InventorySeam
attribute [local irreducible] DelayDepositRepairStock.E DelayDepositRepairStock.N starInventory

/-! ## 1. FAN tiles -/

/-- The physical FAN tile of a typed tile at side `s`. -/
def fanTile (s : Fin 4) (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  FrozenFrames.tile (FanString.outerFrame s) (GlueLift.liftTile (FanString.labelName s) t)

theorem fanTile_face (s : Fin 4) (t : PhysicalTile 3 Label) (d : Direction 3) :
    fanTile s t (turnJ (FanString.outerFrame s) d) =
      (t d).map fun g => FrozenFrames.label (FanString.outerFrame s) (FanString.labelName s g) := by
  unfold fanTile
  rw [tile_face]
  change ((t d).map (FanString.labelName s)).map _ = _
  rw [Option.map_map]
  rfl

/-- **Every tile of the installed FAN family of side `s` is `fanTile s t`, `t` FAN-owned.** -/
theorem mem_fan_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fan s)).stock) :
    ∃ t ∈ FanString.ownFamily.stock, u = fanTile s t := by
  change u ∈ (FanString.family s).stock at hu
  obtain ⟨w, hw, rfl⟩ := (FanString.mem_family_iff s u).mp hu
  obtain ⟨t, ht, rfl⟩ := (FanString.mem_sourceFamily_iff s w).mp hw
  exact ⟨t, ht, rfl⟩

/-! ## 2. Side spellings: heads and joint injectivity -/

/-- The two BF-token labels. -/
def isBF : Label → Bool
  | .bfLaunch _ => true
  | .bfReaderStart _ => true
  | _ => false

theorem labelName_fanHead (s : Fin 4) (g : Label) (hg : isBF g = false) :
    ∃ r, FanString.labelName s g = "c43-r1-" ++ (fanTok s ++ r) := by
  rw [R5StarFanSpellWord.labelName_eq_word]
  label_cases g <;> simp only [isBF, Bool.true_eq_false] at hg <;>
    simp only [R5StarFanSpellWord.word, R5StarFanSpellWord.northWord, R5StarFanSpellWord.baseW,
      R5StarFanSpellWord.tupW, R5StarFanSpellWord.oneW, R5StarFanSpellWord.routeW,
      R5StarFanSpellWord.renderW, List.map_cons, R5StarFanSpellWord.pieceStr,
      R5StarReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem labelName_bfHead (s : Fin 4) (g : Label) (hg : isBF g = true) :
    ∃ r, FanString.labelName s g = "c43-r1-" ++ (bfTok s ++ r) := by
  rw [R5StarFanSpellWord.labelName_eq_word]
  label_cases g <;> simp only [isBF, Bool.false_eq_true] at hg <;>
    simp only [R5StarFanSpellWord.word, R5StarFanSpellWord.renderW, List.map_cons,
      R5StarFanSpellWord.pieceStr, R5StarReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem tok_apart : ∀ s s' : Fin 4, s ≠ s' → Apart (fanTok s) (fanTok s') ∧ Apart (bfTok s) (bfTok s') := by
  decide +kernel

theorem fan_bf_apart : ∀ s s' : Fin 4, Apart (fanTok s) (bfTok s') ∧ Apart (bfTok s) (fanTok s') := by
  decide +kernel

theorem head_or (s : Fin 4) (g : Label) :
    ∃ T r, FanString.labelName s g = "c43-r1-" ++ (T ++ r) ∧
      ((isBF g = false ∧ T = fanTok s) ∨ (isBF g = true ∧ T = bfTok s)) := by
  cases hb : isBF g
  · obtain ⟨r, hr⟩ := labelName_fanHead s g hb
    exact ⟨_, r, hr, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨r, hr⟩ := labelName_bfHead s g hb
    exact ⟨_, r, hr, Or.inr ⟨rfl, rfl⟩⟩

/-- **A framed FAN side spelling determines the side and the typed label.** -/
theorem framed_inj {s s' : Fin 4} {g g' : Label}
    (h : FrozenFrames.label (FanString.outerFrame s) (FanString.labelName s g) =
      FrozenFrames.label (FanString.outerFrame s') (FanString.labelName s' g')) :
    s = s' ∧ g = g' := by
  by_cases hs : s = s'
  · subst hs
    exact ⟨rfl, labelName_injective s (FrozenFrames.label_injective _ h)⟩
  · exfalso
    obtain ⟨T, r, hr, hT⟩ := head_or s g
    obtain ⟨T', r', hr', hT'⟩ := head_or s' g'
    rw [hr, hr'] at h
    unfold FrozenFrames.label at h
    simp only [String.append_assoc] at h
    have h2 := (String.append_right_inj _).mp h
    have hA : Apart T T' := by
      rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hT' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (tok_apart s s' hs).1
      · exact (fan_bf_apart s s').1
      · exact (fan_bf_apart s s').2
      · exact (tok_apart s s' hs).2
    exact apart_ne hA _ _ h2

theorem fanTok_lit (s : Fin 4) (r : String) :
    "c43-r1-" ++ (fanTok s ++ r) = "c43-r1-FAN" ++ (toString s.val ++ r) := by
  simp only [fanTok, String.append_assoc, R5StarFanSpellWord.litMerge, String.reduceAppend]

/-- FAN-token labels lie in the FAN namespace `HA`. -/
theorem headIn_HA (s : Fin 4) (g : Label) (hg : isBF g = false) (j : Fin 4) :
    HeadIn R5StarFNs.HA (FrozenFrames.label j (FanString.labelName s g)) := by
  obtain ⟨r, hr⟩ := labelName_fanHead s g hg
  refine ⟨"c43-r1-FAN", List.Mem.head _, ?_⟩
  rw [FrozenFrames.label, hr, fanTok_lit, String.append_assoc, String.toList_append]
  exact List.prefix_append _ _

/-! ## 3. Shared labels in the FAN-owned family -/

theorem serial_label {xs : List FanStructuralGuide.Pt} {producer : FanStructuralGuide.Pt}
    {incoming : Label} {edge : Nat → Label} {finalPort : Option (Direction 3 × Label)}
    {i : Fin xs.length} {e : Direction 3} {g : Label}
    (h : FanStructuralRoute.serialTile xs producer incoming edge finalPort i e = some g) :
    g = incoming ∨ (∃ k, g = edge k) ∨ ∃ d, finalPort = some (d, g) := by
  simp only [FanStructuralRoute.serialTile] at h
  by_cases h1 : e = FanStructuralGuide.toward (FanStructuralRoute.point xs i)
      (FanStructuralRoute.prior xs producer i)
  · rw [if_pos h1] at h
    cases h
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · rw [if_neg h1] at h
    split at h
    · rename_i hout
      split at hout
      · cases hout
        split_ifs at h
        cases h
        exact Or.inr (Or.inl ⟨_, rfl⟩)
      · split_ifs at h
        cases h
        exact Or.inr (Or.inr ⟨_, hout⟩)
    · simp at h

macro "ns_close " h:ident : tactic => `(tactic| first
  | (exfalso; exact $h)
  | exact ⟨_, rfl⟩)

theorem role_shared (p : Parity) (r : FanStructuralRouteRoles.Role) (d : Direction 3) (g : Label)
    (h : FanStructuralRouteRoles.roleTile p r d = some g)
    (hs : FanStructuralOpenFaces.SharedStationLabel g) : ∃ q, g = .bfLaunch q := by
  cases r with
  | tail i =>
      dsimp only [FanStructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ns_close hs
      · ns_close hs
      · cases hd'; ns_close hs
  | tailFork =>
      dsimp only [FanStructuralRouteRoles.roleTile, FanStructuralRoute.tailForkTile] at h
      split_ifs at h <;> cases h <;> ns_close hs
  | lowerFirst i =>
      dsimp only [FanStructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ns_close hs
      · ns_close hs
      · cases hd'; ns_close hs
  | lowerMiddle i =>
      dsimp only [FanStructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ns_close hs
      · ns_close hs
      · cases hd'; ns_close hs
  | west i =>
      dsimp only [FanStructuralRouteRoles.roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ns_close hs
  | middleFork =>
      dsimp only [FanStructuralRouteRoles.roleTile, FanStructuralRoute.middleForkTile] at h
      split_ifs at h <;> cases h <;> ns_close hs
  | head i =>
      dsimp only [FanStructuralRouteRoles.roleTile, FanStructuralRoute.headTile] at h
      split_ifs at h
      · split at h
        · cases h; ns_close hs
        · rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
          · ns_close hs
          · ns_close hs
          · cases hd'
      · rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
        · ns_close hs
        · ns_close hs
        · cases hd'
  | gate k =>
      dsimp only [FanStructuralRouteRoles.roleTile, gateTile] at h
      split_ifs at h <;> cases h <;> ns_close hs

/-- **Shared labels in a FAN-owned tile**: the FUP entry header label, only on `zm`, or the gate's
BF launch. -/
theorem own_shared (t : PhysicalTile 3 Label) (ht : t ∈ FanString.ownFamily.stock)
    (d : Direction 3) (g : Label) (hd : t d = some g)
    (hs : FanStructuralOpenFaces.SharedStationLabel g) :
    (d = zm ∧ ∃ q, g = .north (.lo q .header 3)) ∨ ∃ q, g = .bfLaunch q := by
  rw [FanString.ownFamily, Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht
  · obtain ⟨p, s, b, q, hq⟩ := (FanStructuralStation.mem_stationFamily_stock_iff t).mp ht
    rcases FanStructuralOpenFaces.station_face_private_or_entry p s b (q, t) hq d g hd with
      hp | ⟨-, -, hdz, hg⟩
    · exact absurd hs hp
    · exact Or.inl ⟨hdz, p, hg⟩
  · obtain ⟨⟨p, r⟩, rfl⟩ := Family.mem_stock.mp ht
    exact Or.inr (role_shared p r d g hd hs)

theorem shared_header (q : Parity) :
    FanStructuralOpenFaces.SharedStationLabel (.north (.lo q .header 3)) := trivial

theorem shared_of_isBF {g : Label} (h : isBF g = true) : FanStructuralOpenFaces.SharedStationLabel g := by
  cases g <;> first | trivial | simp [isBF] at h

/-- The header label in a FAN-owned tile is on its input. -/
theorem header_input {t : PhysicalTile 3 Label} (ht : t ∈ FanString.ownFamily.stock)
    {d : Direction 3} {q : Parity} (hd : t d = some (.north (.lo q .header 3))) :
    d = R5StarFanOrientation.input t := by
  rcases own_shared t ht d _ hd (shared_header q) with ⟨hz, -⟩ | ⟨q', hq'⟩
  · subst hz
    exact R5StarFanOrientation.input_of_recv ht hd rfl
  · cases hq'

/-! ## 4. FUP partners -/

/-- A FUP face label in the FAN namespace is a framed FAN header label of the same side. -/
theorem fup_fan_label {s s' : Fin 4} {k : Nat} {e : Direction 3} {g : Label}
    (hg : isBF g = false)
    (h : R5StarFupContact.fupTile s' k e =
      some (FrozenFrames.label (FanString.outerFrame s) (FanString.labelName s g))) :
    s' = s ∧ ∃ q, g = .north (.lo q .header 3) := by
  rw [R5StarFupContact.fupTile_apply] at h
  obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hx
  by_cases hfan : c.val = 4574 ∨ c.val = 4611
  · have hq : ∃ q : Parity, FupString.labelName s' c =
        FanString.labelName s' (.north (.lo q .header 3)) := by
      rcases R5StarFupContact.labelName_fan s' c hfan with h1 | h1
      · exact ⟨false, by rw [h1, R5StarFanLinks.HeaderLabel.fan_header_label]; rfl⟩
      · exact ⟨true, by rw [h1, R5StarFanLinks.HeaderLabel.fan_header_label]; rfl⟩
    obtain ⟨q, hq⟩ := hq
    rw [hq] at hxl
    obtain ⟨h1, h2⟩ := framed_inj (s := s') (hxl.trans rfl)
    exact ⟨h1, q, h2.symm⟩
  · exfalso
    have hl : FupString.labelName s' c = "c43-r1-FUP" ++ (FupString.sideText s' ++ ":" ++
        FupSpellingData.tailName c) := by
      unfold FupString.labelName FupString.fupPrefix
      rw [if_neg (fun h => hfan (Or.inl h)), if_neg (fun h => hfan (Or.inr h))]
      simp only [String.append_assoc]
    obtain ⟨r, hr⟩ := labelName_fanHead s g hg
    rw [hl, hr, fanTok_lit] at hxl
    unfold FrozenFrames.label at hxl
    simp only [String.append_assoc] at hxl
    exact apart_ne (by decide +kernel) _ _ hxl

/-! ## 5. The sources -/

/-- The block sources: FAN-owned typed tiles of every side, with their U* membership. -/
inductive Src where
  | fan (s : Fin 4) (t : PhysicalTile 3 Label) (ht : t ∈ FanString.ownFamily.stock)
      (hmem : fanTile s t ∈ starInventory.stock)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .fan s t _ _ => fanTile s t

/-- The designated input face of a source: the typed input, turned by the frame. -/
noncomputable def input : Src → Direction 3
  | .fan s t _ _ => turnJ (FanString.outerFrame s) (R5StarFanOrientation.input t)

theorem input_label (s : Fin 4) (t : PhysicalTile 3 Label) (ht : t ∈ FanString.ownFamily.stock) :
    ∃ g, t (R5StarFanOrientation.input t) = some g :=
  let ⟨g, hg, _⟩ := (R5StarFanOrientation.input_spec t ht).1
  ⟨g, hg⟩

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .fan s t ht _ => by
      obtain ⟨g, hg⟩ := input_label s t ht
      simp only [tileRaw, input, fanTile_face, hg, Option.map_some, Option.isSome_some]

theorem byte7_fan : ∀ s : Fin 4, R5StarOrientationRaceRet.byte7OK ("c43-r1-" ++ fanTok s) = true := by
  decide +kernel

theorem byte7_bf : ∀ s : Fin 4, R5StarOrientationRaceRet.byte7OK ("c43-r1-" ++ bfTok s) = true := by
  decide +kernel

/-- No framed FAN label is a port label. -/
theorem not_port (s : Fin 4) (g : Label) :
    ¬ R5SeedRootedNative.portP
      (FrozenFrames.label (FanString.outerFrame s) (FanString.labelName s g)) := by
  obtain ⟨T, r, hr, hT⟩ := head_or s g
  rw [hr, ← String.append_assoc]
  apply R5StarOrientationRaceRet.not_port_of_byte7
  rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact byte7_fan s
  · exact byte7_bf s

theorem hinOK : ∀ s : Src, ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s)
  | .fan s t ht _ => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz] at hl
      obtain ⟨g, hg⟩ := input_label s t ht
      simp only [tileRaw, input, fanTile_face, hg, Option.map_some, Option.some.injEq] at hl
      rw [← hl] at hport
      exact not_port s g hport

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .fan _ _ _ hmem => hmem

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## 6. The cone case -/

/-- The child outside the block: a tile receiving the framed BF launch of a FAN gate. -/
def BFChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (s : Fin 4) (q : Parity), u e.opposite =
    some (FrozenFrames.label (FanString.outerFrame s) (FanString.labelName s (.bfLaunch q)))

/-- The `ConeLaw` clause of one source, with the BF child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ BFChild u e

theorem turn_symm_opp (j : Fin 4) (d : Direction 3) :
    (turnJ j).symm (turnJ j d).opposite = d.opposite := by
  rw [← turnJ_opp, Equiv.symm_apply_apply]

/-- **The FAN contact law, every side and every FAN-owned tile.** -/
theorem fan_case (s : Fin 4) (t : PhysicalTile 3 Label) (ht : t ∈ FanString.ownFamily.stock)
    (hmem : fanTile s t ∈ starInventory.stock) : Case (.fan s t ht hmem) := by
  intro u e hu hpos
  change 0 < bondStrength R5Platform.glue.interactionLaw (fanTile s t) u e at hpos
  obtain ⟨L, hX, hT⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, turnJ (FanString.outerFrame s) d = e :=
    ⟨(turnJ (FanString.outerFrame s)).symm e, Equiv.apply_symm_apply _ _⟩
  rw [fanTile_face] at hX
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hX
  by_cases hdi : d = R5StarFanOrientation.input t
  · exact Or.inl (by rw [hdi]; rfl)
  cases hbf : isBF g
  · rcases R5StarFNs.fanNs_owner u hu _ _ hT (headIn_HA s g hbf _) with ⟨s'', hs''⟩ | ⟨s', hs'⟩
    · exfalso
      obtain ⟨k, -, rfl⟩ := R5StarFupContact.mem_fup_stock s'' u hs''
      obtain ⟨-, q, rfl⟩ := fup_fan_label hbf hT
      exact hdi (header_input ht hg)
    · obtain ⟨t', ht', rfl⟩ := mem_fan_stock s' u hs'
      obtain ⟨d', hd'⟩ : ∃ d', turnJ (FanString.outerFrame s') d' =
          (turnJ (FanString.outerFrame s) d).opposite :=
        ⟨_, Equiv.apply_symm_apply _ _⟩
      rw [← hd', fanTile_face] at hT
      obtain ⟨g', hg', hgl⟩ := Option.map_eq_some_iff.mp hT
      obtain ⟨rfl, rfl⟩ := framed_inj hgl.symm
      have hdd : d' = d.opposite := by
        rw [← turn_symm_opp (FanString.outerFrame s) d, ← hd', Equiv.symm_apply_apply]
      subst hdd
      have hcl := R5StarFanOrientation.own_closure ht ht' d g hg hg' hdi
      refine Or.inr (Or.inl ⟨.fan s t' ht' hu, rfl, ?_⟩)
      change (turnJ (FanString.outerFrame s) d).opposite =
        turnJ (FanString.outerFrame s) (R5StarFanOrientation.input t')
      rw [← turnJ_opp, hcl]
  · rcases own_shared t ht d g hg (shared_of_isBF hbf) with ⟨-, q, rfl⟩ | ⟨q, rfl⟩
    · simp [isBF] at hbf
    · exact Or.inr (Or.inr ⟨s, q, hT⟩)

/-- **Every source of the block satisfies its case.** -/
theorem case : ∀ s : Src, Case s
  | .fan s t ht hmem => fan_case s t ht hmem

/-- **The FAN child of the FUP block is a source of this block on that face.** -/
theorem fanChild_src (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (h : R5StarOrientationFup.FanChild u e) : ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨s, s', label, hfan, hl, hlab⟩ := h
  obtain ⟨t', ht', rfl⟩ := mem_fan_stock s' u hfan
  obtain ⟨d', hd'⟩ : ∃ d', turnJ (FanString.outerFrame s') d' = e.opposite :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  rw [← hd', fanTile_face] at hl
  obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp hl
  have hq : ∃ q : Parity, FrozenFrames.label (FupString.outerFrame s)
      (if q then FupString.fanOdd s else FupString.fanEven s) = FrozenFrames.label
        (FanString.outerFrame s') (FanString.labelName s' g') := by
    rcases hlab with h1 | h1
    · exact ⟨false, h1.symm⟩
    · exact ⟨true, h1.symm⟩
  obtain ⟨q, hq⟩ := hq
  rw [← R5StarFanLinks.HeaderLabel.fan_header_label] at hq
  obtain ⟨rfl, rfl⟩ := framed_inj (s := s) (hq.trans rfl)
  refine ⟨.fan s t' ht' hu, rfl, ?_⟩
  change e.opposite = turnJ (FanString.outerFrame s) (R5StarFanOrientation.input t')
  rw [← hd', ← header_input ht' hg']

end Tile.Section4.Round3.R5StarOrientationFan

#print axioms Tile.Section4.Round3.R5StarOrientationFan.framed_inj
#print axioms Tile.Section4.Round3.R5StarOrientationFan.own_shared
#print axioms Tile.Section4.Round3.R5StarOrientationFan.hin
#print axioms Tile.Section4.Round3.R5StarOrientationFan.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationFan.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationFan.fan_case
#print axioms Tile.Section4.Round3.R5StarOrientationFan.case
#print axioms Tile.Section4.Round3.R5StarOrientationFan.fanChild_src

-- Omit this namespace only from Lean 4.33's optional theorem-suggestion index;
-- its exporter exceeds the default recursion depth. All proof terms remain checked.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "R5StarOrientationFan"
