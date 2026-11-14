/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectBFReceiver
import Tile.Section4.Round3.R5StarOrientationSelectKeyedContact
import Tile.Section4.Round3.R5StarOrientationSelectOddLaunch

/-!
# Whole-U* contact for actual odd ALIGN/PACE keyed endpoints

These are precisely the odd keyed supplement's head-50 constructors for
ALIGN and PACE. Their only non-input face is the even-launch interface.
Every matching U* tile is proved to be an actual even station occurrence
with the matching face as its predecessor. No odd source-role inverse,
receiver-closure premise, catalogue check or path-index enumeration occurs.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectKeyedLaunch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open FamilySelectKeyedRouteStructural
open R5StarOrientationSelectKeyedFibre (renderKeyed)
open R5StarOrientationSelectKeyedClassifier (queryLabel rendered_face)
open R5StarOrientationSelectOccurrence (EvenOccurrence stock_coverage)
open R5SelExhaustion (σk σk_opp DigitBF bfStem)

attribute [local irreducible] Inventory.stock Family.stock
  PassDriverSelect.Data.stock PassDriverSelect.Data.rows
  DelayDepositRepairStock.starInventory

/-- Exactly the two BF consumer keys whose odd return launches even SELECT. -/
inductive LaunchKey | align | pace

def sourceKey : LaunchKey → Key
  | .align => .align
  | .pace => .pace

def index (c : LaunchKey) : Index := ⟨true, sourceKey c, .head 50⟩
def tile (k : Fin 4) (c : LaunchKey) : PhysicalTile 3 String := renderKeyed k (index c)
def input (k : Fin 4) : Direction 3 := σk k zm
def output (k : Fin 4) : Direction 3 := σk k zp
def query (k : Fin 4) (c : LaunchKey) : String := queryLabel k true (sourceKey c) .launch

/-- The terminal endpoint of the source head polyline, not a path-index scan. -/
theorem last_source_faces :
    sourceFaces (.head 50) = serial (zm, .headEdge 49) (zp, .launch) := rfl

theorem native_pred (k : Fin 4) (c : LaunchKey) :
    R5StarOrientationSelectKeyedRoles.pred k (index c) = input k := rfl

theorem member_star (k : Fin 4) (c : LaunchKey) :
    tile k c ∈ DelayDepositRepairStock.starInventory.stock :=
  R5StarOrientationSelectKeyedRoles.member_star k (index c)

theorem output_face (k : Fin 4) (c : LaunchKey) :
    tile k c (output k) = some (query k c) :=
  rendered_face k (index c) zp .launch (by rfl)

/-- The concrete launch spelling supplies the BF premise of the receiver
transport. No namespace or fibre condition is left to a caller. -/
theorem query_digitBF (k : Fin 4) (c : LaunchKey) : DigitBF k (query k c) := by
  have hprefix : "c43-r1-" ++ "BF" = "c43-r1-BF" := rfl
  have hn : DigitBF k (spell k true (sourceKey c) .launch) := by
    cases c
    · refine ⟨SelectStoreSpelling.P5 ++ ("H.al" ++ ",3]]]"), ?_⟩
      change spell k true .align .launch = _
      simpa only [bfStem, ← String.append_assoc, hprefix] using SelectStoreSpelling.keyed_align k
    · refine ⟨SelectStoreSpelling.P5 ++ ("H.pa" ++ ",3]]]"), ?_⟩
      change spell k true .pace .launch = _
      simpa only [bfStem, ← String.append_assoc, hprefix] using SelectStoreSpelling.keyed_pace k
  exact hn.append (FrozenFrames.suffix (CBPElbow.cbpFrameIndex k))

/-- The six existing foreign BF tail constructors are H.sel/H.out ports;
none has either concrete H.al/H.pa launch spelling, in any frame. -/
theorem query_not_foreign (k : Fin 4) (c : LaunchKey) (e : Direction 3) :
    ¬ R5BFNamespaceCensus.ForeignBF e (query k c) := by
  rintro ⟨d, frame, tail, htail, heq, _⟩
  obtain ⟨ck, hk⟩ := SelectStoreSpelling.toString_fin4 k
  obtain ⟨cd, hd⟩ := SelectStoreSpelling.toString_fin4 d
  have hs : ∀ s : String, toString s = s := fun _ => rfl
  have hchars := congrArg String.toList heq
  rcases R5CertSelNativeProved.bfTails_cases tail htail with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases c <;>
      simp [query, queryLabel, sourceKey, FrozenFrames.label, spell,
        launchSpell, parityName, R5CertSelNativeProved.lnE, hs,
        String.toList_append, List.append_assoc, hk, hd] at hchars

/-- Every actual receiver of this endpoint's launch over the complete
repaired U* is an actual even station with its native input facing us. -/
theorem output_receiver (k : Fin 4) (c : LaunchKey) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hface : u (output k).opposite = some (query k c)) :
    ∃ o : EvenOccurrence k, u = o.tile ∧ (output k).opposite = o.pred := by
  have hr := R5StarOrientationSelectBFReceiver.receiver_star_BF
    k (index c) zp .launch (by rfl) (query_digitBF k c) u hu hface
  rcases hr with ⟨v, hv, l, hvl, hspell, hphysical⟩ |
      ⟨v, hv, l, hvl, hspell, hphysical⟩ |
      ⟨idx, p, hp, hspell, hphysical⟩ | ⟨fam, _, _, hforeign⟩
  · have hv' : v ∈ (R5SelExhaustion.tab k).base.data.stock := by
      rw [R5CertSelNativeProved.tab_data k]
      exact hv
    rcases (stock_coverage (R5SelExhaustion.tab k).base.data v).mp hv' with
      ⟨o, rfl⟩ | hext
    · have hd := R5StarOrientationSelectKeyedEvenBoundary.station_keyed_match_pred
        o zp.opposite l hvl true (sourceKey c) .launch hspell.symm
      refine ⟨o, hphysical, ?_⟩
      change (σk k zp).opposite = σk k o.sourcePred
      rw [σk_opp, hd]
    · obtain ⟨_, _, hd, _⟩ :=
        R5StarOrientationSelectKeyedEvenBoundary.extra_keyed_match_output
          k v hext zp.opposite l hvl true (sourceKey c) .launch hspell.symm
      exact False.elim (Direction.opposite_ne_self zp hd)
  · apply False.elim
    exact R5StarOrientationSelectOddLaunch.stock_ne_keyed_odd_launch
      k v hv zp.opposite l hvl (sourceKey c)
      (by cases c <;> simp [sourceKey]) hspell
  · have hp' : p = .launch :=
      R5StarOrientationSelectKeyedPortInverse.spelled_port_inv
        k idx.parity true idx.key (sourceKey c) p .launch hspell
    subst p
    have hd := sourceFaces_portFace idx.role zp.opposite .launch hp
    change zp.opposite = zp at hd
    exact False.elim (Direction.opposite_ne_self zp hd)
  · exact False.elim (query_not_foreign k c (output k).opposite hforeign)

/-- Actual two-face support, pulled back through the installed CBP frame. -/
theorem noninput_face (k : Fin 4) (c : LaunchKey) (e : Direction 3)
    (label : String) (hface : tile k c e = some label)
    (hne : e ≠ input k) : e = output k := by
  let perm : Direction 3 ≃ Direction 3 :=
    FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)
  let d : Direction 3 := perm.symm e
  have he : σk k d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply _ _
  have hf : renderKeyed k (index c) (σk k d) = some label := by
    rw [he]
    exact hface
  obtain ⟨p, hp, _⟩ :=
    R5StarOrientationSelectKeyedContact.rendered_face_some k (index c) d label hf
  change sourceFaces (.head 50) d = some p at hp
  rw [last_source_faces] at hp
  rcases serial_elim (zm, .headEdge 49) (zp, .launch) d p hp with
    ⟨hd, _⟩ | ⟨hd, _⟩
  · exact False.elim (hne (he.symm.trans (congrArg (σk k) hd)))
  · exact he.symm.trans (congrArg (σk k) hd)

/-- Whole-U* contact law for the actual odd ALIGN/PACE terminal-head
subfamily, over every positive face and every physical receiver alias. -/
theorem positive_contact (k : Fin 4) (c : LaunchKey)
    (u : PhysicalTile 3 String) (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (e : Direction 3)
    (hpositive : 0 < bondStrength R5Platform.glue.interactionLaw (tile k c) u e) :
    e = input k ∨ ∃ o : EvenOccurrence k, u = o.tile ∧ e.opposite = o.pred := by
  by_cases hin : e = input k
  · exact Or.inl hin
  · right
    obtain ⟨label, hsource, hreceiver⟩ :=
      R5StarOrientationProjection.positive_faces _ _ _ hpositive
    have hout := noninput_face k c e label hsource hin
    subst e
    have hl : label = query k c :=
      Option.some.inj (hsource.symm.trans (output_face k c))
    exact output_receiver k c u hu (by simpa only [hl] using hreceiver)

end Tile.Section4.Round3.R5StarOrientationSelectKeyedLaunch

#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedLaunch.output_receiver
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedLaunch.positive_contact
