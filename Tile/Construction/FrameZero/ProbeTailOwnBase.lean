/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.ProbeTailOwnClass
public import Tile.Construction.FrameZero.Base
public import Tile.Construction.FrameZero.ReaderDrop
public import Tile.Construction.Prefix.PrefixeTypedFamily
public import Tile.Construction.Family.OwnedSpellInjChars
public import Tile.Construction.Prefix.NorthStationHeads
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
# The owners of the P5 class inside the frame-zero sources (P5T, step 5, part (iii), first half)

Inside the Z10B source `Z10BStructural.base` and the structural Q6E source
`Tile.Construction.Prefix.Lo3PrefixEven.sourceBase`, only the PROBE station and PROBE reset
components present a label of the P5 class `HP5` (`Tile.Construction.FrameZero.ProbeTailOwnClass`),
with one designed exception: the seal heads (odd seal in Z10B, even seal in Q6E) launch the next
PROBE row across `zp` with the PROBE head label.  Every other component (seed legs and root, DROP7,
the odd Q6SER stations, the working reset, the periodic return, the even station, the other seal
ports) spells a literal stem prefix-incomparable with every head of `HP5` (`sep_tac`: a decided
`Sep` on short literals).

The Q6SER labels, the seed legs and the even seal ports are compared at the character level
instead (`not_cls_list`, `not_cls_append`): the heads are read through
`HP5c` (`HP5c_eq : HP5.map String.toList = HP5c`), a typed Q6SER label through its character grammar
`Tile.Construction.Family.OwnedSpellInjChars.labelChars` with the state name replaced by its root
`Q6SER.`, and the kernel finds the first differing character.

* `q6_label_off`: no Q6SER typed label (either parity) is in the class;
* `seed_off`, `drop_off`, `odd_off`, `wreset_off`, `return_off`, `seal_face`, `even_off`,
  `evenSeal_face`: the component walks;
* `classShaped_base`: the class labels of the Z10B source are unframed (the input of
  `Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_z10b`);
* `base_fibre_mem`, `q6e_fibre_mem`: **a frame-zero receiver of a class label is a PROBE station
  or reset tile, or a seal tile at the launch label on `zp`.**

No stock is enumerated.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnBase

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Construction.Family.ProbeTailOwnStrings
open Tile.Construction.FrameZero.ProbeTailOwnClass
open Tile.Construction.FrameZero.ProbeTailOwnFibre (ClassShaped)

/-! ## 1. Separation: `p5_sep_tac` of `Tile.Construction.Family.ProbeTailOwnStrings`, and the
character-level test -/

macro "sep_tac" : tactic => `(tactic| p5_sep_tac)

/-- The heads of the class as character lists: the PROBE heads by their grammar
(`Tile.Construction.Prefix.NorthStationHeads.HProbeL`), then the reset heads. -/
def HP5c : List (List Char) := Tile.Construction.Prefix.NorthStationHeads.HProbeL ++
    HReset.map String.toList

/-- The PROBE heads are the grammar heads: the one comparison of the literal list with its
grammar. -/
theorem HProbe_toList : HProbe.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.HProbeL := by
  decide +kernel

/-- The character lists of the class heads are `HP5c`. -/
theorem HP5c_eq : HP5.map String.toList = HP5c := by
  rw [HP5, List.map_append, HProbe_toList, HP5c]

/-- The character list of a class head is in `HP5c`. -/
theorem mem_HP5c {s : String} (hs : s ∈ HP5) : s.toList ∈ HP5c := by
  rw [← HP5c_eq]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- A label whose character list no head is a prefix of is outside the class. -/
theorem not_cls_list {ℓ : String} {L : List Char} (hl : ℓ.toList = L)
    (h : HP5c.all (fun c => !c.isPrefixOf L) = true) : ¬ P5Cls ℓ := by
  rintro ⟨hd, hmem, hpre⟩
  have h1 := List.all_eq_true.mp h hd.toList (mem_HP5c hmem)
  rw [hl] at hpre
  rw [List.isPrefixOf_iff_prefix.mpr hpre] at h1
  simp at h1

/-- The same for a label given by its character list. -/
theorem not_cls_ofList {L : List Char} (h : HP5c.all (fun c => !c.isPrefixOf L) = true) :
    ¬ P5Cls (String.ofList L) :=
  not_cls_list String.toList_ofList h

/-- The same for a closed label: the kernel reads its own characters. -/
theorem not_cls_str {ℓ : String} (h : HP5c.all (fun c => !c.isPrefixOf ℓ.toList) = true) :
    ¬ P5Cls ℓ :=
  not_cls_list rfl h

/-- A stem prefix-incomparable with every head separates, whatever follows it. -/
theorem not_cls_append {a b : String}
    (h : HP5c.all (fun c => !c.isPrefixOf a.toList && !a.toList.isPrefixOf c) = true) :
    ¬ P5Cls (a ++ b) := by
  rintro ⟨hd, hmem, hpre⟩
  have h1 := List.all_eq_true.mp h hd.toList (mem_HP5c hmem)
  rw [String.toList_append] at hpre
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append a.toList b.toList) with
    h' | h'
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
    simp at h1
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
    simp at h1

/-! ## 2. The Q6SER labels -/

section Q6SER

open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling

/-- Every Q6SER state name begins with `Q6SER.`, at the character level. -/
theorem q6_nameChars_stem (s : State) :
    ∃ r : List Char, Tile.Construction.Family.OwnedSpellInjChars.nameChars s = chars% "Q6SER." ++
        r := by
  cases s <;> exact ⟨_, rfl⟩

/-- Pass to the character grammar, unfold it, put the state-name root `hr` in place of the
state name, and let the kernel find the first character that differs from every head. -/
macro "q6_tac" hr:ident : tactic =>
  `(tactic| (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
             apply not_cls_ofList
             dsimp only [Tile.Construction.Family.OwnedSpellInjChars.labelChars,
                 Tile.Construction.Family.OwnedSpellInjChars.northPortChars,
               Tile.Construction.Family.OwnedSpellInjChars.northBaseChars,
                   Tile.Construction.Family.OwnedSpellInjChars.stateChars,
               Tile.Construction.Family.OwnedSpellInjChars.transitionChars,
                   Tile.Construction.Family.OwnedSpellInjChars.guidePortChars,
               Tile.Construction.Family.OwnedSpellInjChars.resetKeyChars]
             rewrite [$hr:ident]
             kernel_rfl))

/-- The same for a label without a state name before its first difference. -/
macro "q6_tac0" : tactic =>
  `(tactic| (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
             exact not_cls_ofList (by kernel_rfl)))

/-- The north ports: the state-name root `Q6SER.` separates. -/
theorem q6_north_off (g : NorthPort) : ¬ P5Cls (labelSpell (.north g)) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := q6_nameChars_stem s
    cases p <;> q6_tac hr
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    obtain ⟨r, hr⟩ := q6_nameChars_stem c
    cases p <;> q6_tac hr

/-- The guide, reset-start, double-store and seal-mark ports: the state-name root separates. -/
theorem q6_state_off (p : Parity) (s : State) :
    (∀ port, ¬ P5Cls (labelSpell (.guide p s port))) ∧
    ¬ P5Cls (labelSpell (.resetStart p (.dormant s))) ∧
    (∀ b, ¬ P5Cls (labelSpell (.doubleIn p s b))) ∧
    (∀ b, ¬ P5Cls (labelSpell (.doubleOut p s b))) ∧
    (∀ b i, ¬ P5Cls (labelSpell (.doubleEdge p s b i))) ∧
    ¬ P5Cls (labelSpell (.markIn p s)) ∧
    (∀ i, ¬ P5Cls (labelSpell (.markEdge p s i))) := by
  obtain ⟨r, hr⟩ := q6_nameChars_stem s
  refine ⟨fun port => ?_, ?_, fun b => ?_, fun b => ?_, fun b i => ?_, ?_, fun i => ?_⟩
  · cases p <;> cases port <;> q6_tac hr
  all_goals (cases p <;> q6_tac hr)

/-- **No Q6SER typed label is in the P5 class**, at either parity: the state-name root
`Q6SER.` (or a private Q6SER namespace) separates. -/
theorem q6_label_off (l : Label) : ¬ P5Cls (labelSpell l) := by
  cases l with
  | north g => exact q6_north_off g
  | downDown g => q6_tac0
  | entryRoute => q6_tac0
  | guide p s port => exact (q6_state_off p s).1 port
  | resetStart p key =>
    cases key with
    | complete => cases p <;> q6_tac0
    | dormant s => exact (q6_state_off p s).2.1
  | doubleIn p s b => exact (q6_state_off p s).2.2.1 b
  | doubleOut p s b => exact (q6_state_off p s).2.2.2.1 b
  | doubleEdge p s b i => exact (q6_state_off p s).2.2.2.2.1 b i
  | markIn p s => exact (q6_state_off p s).2.2.2.2.2.1
  | markEdge p s i => exact (q6_state_off p s).2.2.2.2.2.2 i
  | backwriteIn | backwriteResume => q6_tac0
  | backwriteEdge i => q6_tac0

end Q6SER

/-! ## 3. The Z10B components -/

/-- Face-label freeness of a family from the class. -/
def Off (F : Tile.Construction.Family.Family String) : Prop :=
  ∀ τ ∈ F.stock, ∀ (e : Direction 3) (l : String), τ e = some l → ¬ P5Cls l

/-! ### Seed -/

theorem leg_off (l : Tile.Construction.Labels.LegSource.Label) : ¬ P5Cls
    (Tile.Construction.Labels.LegSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> exact not_cls_str (by kernel_rfl)

theorem root_off : ¬ P5Cls Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  sep_tac

theorem seed_off : Off Tile.Construction.FrameZero.Seed.family := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      ¬ P5Cls l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_off m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_off .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_off)

/-! ### DROP7 -/

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_off (g : String) : ¬ P5Cls (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs <;> sep_tac

theorem bridge_off (g : String) (k : Nat) : ¬ P5Cls (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  sep_tac

theorem oldLaunch_off : ¬ P5Cls (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  sep_tac

theorem private_prefix_off (g : String) : ¬ P5Cls ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  sep_tac

theorem portLabel_off : ¬ P5Cls Tile.Construction.Labels.DRPString.portLabel := by
  unfold Tile.Construction.Labels.DRPString.portLabel
  sep_tac

theorem old_off : Off Tile.Construction.FrameZero.Drop.oldFamily := by
  intro τ hτ e l hl hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => by subst hg; exact prefix_off g hn)
    (fun g k hg => by subst hg; exact bridge_off g k hn)
    (fun hg => by subst hg; exact oldLaunch_off hn)] at hm
  exact Finset.notMem_empty _ hm

theorem private_off : Off Tile.Construction.FrameZero.Drop.privateFamily := by
  intro τ hτ e l hl hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => by subst hg; exact portLabel_off hn)
    (fun g hg => by subst hg; exact private_prefix_off g hn)] at hm
  exact Finset.notMem_empty _ hm

theorem drop_off : Off Tile.Construction.FrameZero.Drop.family := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_off τ h e l hl
  · exact private_off τ h e l hl

end Drop

/-! ### The odd stations -/

theorem odd_off : Off Tile.Construction.Prefix.OddFamily.stringFamily := by
  intro τ hτ e l h
  obtain ⟨s, b, q, a, -, rfl⟩ := (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff
      τ).mp hτ
  change (a e).map Tile.Construction.Prefix.Spelling.labelSpell = some l at h
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact q6_label_off m

/-! ### The working reset -/

section WorkingReset

open Tile.Construction.Prefix.WorkingReset

theorem namespace_off (l : String) : ¬ P5Cls (namespaceReset l) := by
  dsimp only [namespaceReset]
  sep_tac

theorem first_off (a : Tile.Construction.Prefix.Stitch.ResetPhase) : ¬ P5Cls (firstLabel a) := by
  cases a <;> dsimp only [firstLabel, namespaceReset, resetEntry] <;> sep_tac

theorem final_off (a : Tile.Construction.Prefix.Stitch.ResetPhase) : ¬ P5Cls (finalLabel a) := by
  cases a <;> dsimp only [finalLabel, namespaceReset, returnEntry] <;> sep_tac

theorem edge_off (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) : ¬ P5Cls
    (edge a k) := by
  dsimp only [edge, namespaceReset]
  sep_tac

theorem reset_role_off (r : ResetRole) (e : Direction 3) (l : String)
    (h : faces r e = some l) : ¬ P5Cls l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [faces, resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact first_off _
      | with_reducible exact final_off _
      | with_reducible exact edge_off _ _
  | inr b =>
    cases b <;>
      simp only [faces, resetFork, Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact first_off _
      | with_reducible exact namespace_off _

theorem wreset_off : Off Tile.Construction.Prefix.WorkingReset.family := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := recipe.gen_surjective i
  change recipe.gen i e = some l at h
  rw [← hr] at h
  exact reset_role_off r e l h

end WorkingReset

/-! ### The periodic return -/

theorem return_port_off (a : Tile.Construction.Prefix.Return.Port) : ¬ P5Cls
    (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;> sep_tac

theorem return_off : Off Tile.Construction.Prefix.Return.family := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
  change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some l at h
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact return_port_off m

/-! ### The odd seal: every port but the launch is off; the launch sits on `zp` -/

/-- The PROBE launch label the odd seal head emits (even parity, state `HEAD`). -/
abbrev oddLaunch : String := Tile.Construction.Prefix.ProbeReader.labelSpell
    (.north (.lo false .head 3))

theorem seal_port_off (p : Tile.Construction.Prefix.SealLN.Port) (hp : p ≠ .launch) :
    ¬ P5Cls (Tile.Construction.Prefix.SealLN.spell p) := by
  cases p
  case launch => exact absurd rfl hp
  all_goals
    (dsimp only [Tile.Construction.Prefix.SealLN.spell,
        Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
     sep_tac)

/-- A typed seal face is the launch only on `zp`. -/
theorem seal_launch_zp (r : Tile.Construction.Prefix.SealLN.Role) (e : Direction 3)
    (h : Tile.Construction.Prefix.SealLN.typedFaces r e = some .launch) : e = zp := by
  cases r with
  | cap i =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces, Tile.Construction.Prefix.SealLN.capTile,
      Tile.Construction.Prefix.SealLN.serialTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals first
      | assumption
      | (cases h)
  | west i =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces,
        Tile.Construction.Prefix.SealLN.serialTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals first
      | assumption
      | (cases h)
  | head i =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces,
        Tile.Construction.Prefix.SealLN.serialTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals first
      | assumption
      | (cases h)
  | fork =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces, Tile.Construction.Prefix.SealLN.forkTile]
        at h
    split_ifs at h <;> cases h

/-- **The odd seal**: a class label on a seal tile is the launch, on `zp`. -/
theorem seal_face (τ : PhysicalTile 3 String) (hτ : τ ∈
    Tile.Construction.Prefix.SealLN.family.stock)
    (e : Direction 3) (l : String) (h : τ e = some l) (hc : P5Cls l) :
    e = zp ∧ l = oddLaunch := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
  change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
      Tile.Construction.Prefix.SealLN.spell = some l at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  by_cases hl : m = .launch
  · subst hl
    exact ⟨seal_launch_zp r e hm, rfl⟩
  · exact absurd hc (seal_port_off m hl)

/-! ## 4. The Z10B source -/

/-- **The class labels of the Z10B source are unframed.** -/
theorem classShaped_base : ClassShaped Z10BStructural.base P5Cls := by
  intro y hy d m hm hc
  rw [Z10BStructural.mem_base_stock] at hy
  rcases hy with hseed | hdrop | hcore
  · exact absurd hc (seed_off y hseed d m hm)
  · exact absurd hc (drop_off y hdrop d m hm)
  · rw [Tile.Construction.FrameZero.Core.mem_core_stock] at hcore
    rcases hcore with hodd | hreset | hret | hseal | hps | hpr
    · exact absurd hc (odd_off y hodd d m hm)
    · exact absurd hc (wreset_off y hreset d m hm)
    · exact absurd hc (return_off y hret d m hm)
    · obtain ⟨-, rfl⟩ := seal_face y hseal d m hm hc
      exact Closed.unframed (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2
    · exact (station_shaped y hps d m hm).unframed
    · exact (reset_shaped y hpr d m hm).unframed

/-- **A frame-zero receiver of a class label in the Z10B source is a PROBE station or reset
tile, or a seal tile at the launch label on `zp`.** -/
theorem base_fibre_mem (d : Direction 3) (ℓ : String) (hℓ : P5Cls ℓ)
    (x : PhysicalTile 3 String) (hx : x ∈ Z10BStructural.base.fibre d (some ℓ)) :
    x ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      x ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock ∨
      (x ∈ Tile.Construction.Prefix.SealLN.family.stock ∧ d = zp ∧ ℓ = oddLaunch) := by
  obtain ⟨hx, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
  rw [Z10BStructural.mem_base_stock] at hx
  rcases hx with hseed | hdrop | hcore
  · exact absurd hℓ (seed_off x hseed d ℓ hd)
  · exact absurd hℓ (drop_off x hdrop d ℓ hd)
  · rw [Tile.Construction.FrameZero.Core.mem_core_stock] at hcore
    rcases hcore with hodd | hreset | hret | hseal | hps | hpr
    · exact absurd hℓ (odd_off x hodd d ℓ hd)
    · exact absurd hℓ (wreset_off x hreset d ℓ hd)
    · exact absurd hℓ (return_off x hret d ℓ hd)
    · obtain ⟨rfl, rfl⟩ := seal_face x hseal d ℓ hd hℓ
      exact Or.inr (Or.inr ⟨hseal, rfl, rfl⟩)
    · exact Or.inl hps
    · exact Or.inr (Or.inl hpr)

/-! ## 5. The structural Q6E source -/

section Even

open Tile.Construction.Prefix.EvenStation

theorem backwriteIn_off : ¬ P5Cls backwriteIn := by
  unfold backwriteIn
  sep_tac

theorem backwriteResume_off : ¬ P5Cls backwriteResume := by
  unfold backwriteResume
  sep_tac

theorem backwriteEdge_off (i : Nat) : ¬ P5Cls (backwriteEdge i) := by
  dsimp only [backwriteEdge]
  sep_tac

theorem evenSpell_off (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) : ¬ P5Cls
    (evenSpell l) := by
  cases l
  case backwriteIn => exact backwriteIn_off
  case backwriteResume => exact backwriteResume_off
  all_goals exact q6_label_off _

theorem spellTile_off (t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (e : Direction 3)
    (ℓ : String) (h : spellTile t e = some ℓ) : ¬ P5Cls ℓ := by
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_off l

/-- No face label of an even station piece is in the class (the walk of
`Tile.Construction.Prefix.EvenSourceLabels.stationPiece_shaped`). -/
theorem stationPiece_off (s : Tile.Construction.Prefix.State.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q, t) ∈ stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : ¬ P5Cls ℓ := by
  simp only [stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_off t0 e ℓ h
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases (fun ℓ => ¬ P5Cls ℓ)
        backwriteIn_off
      backwriteResume_off backwriteEdge_off i e ℓ h
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_off t0 e ℓ h

/-- **The even station** presents no class label. -/
theorem even_off : Off Tile.Construction.Prefix.EvenStation.family := by
  intro t ht e ℓ h
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ stationPiece i.1.1 i.1.2 := List.getElem_mem i.2.isLt
  exact stationPiece_off i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

end Even

/-- The PROBE launch label the even seal head emits (odd parity, state `HEAD`). -/
abbrev evenLaunch : String := Tile.Construction.Prefix.ProbeReader.labelSpell
    (.north (.lo true .head 3))

theorem evenSeal_port_off (p : Tile.Construction.Prefix.SealLN.Port) (hp : p ≠ .launch) :
    ¬ P5Cls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p
  case launch => exact absurd rfl hp
  case edge ph i =>
    dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
    simp only [String.append_assoc]
    exact not_cls_append (by kernel_rfl)
  all_goals exact not_cls_str (by kernel_rfl)

/-- **The even seal**: a class label on a retained seal tile is the launch, on `zp`. -/
theorem evenSeal_face (τ : PhysicalTile 3 String)
    (hτ : τ ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (e : Direction 3) (l : String) (h : τ e = some l) (hc : P5Cls l) :
    e = zp ∧ l = evenLaunch := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r e).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some l at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  by_cases hl : m = .launch
  · subst hl
    refine ⟨?_, rfl⟩
    cases r with
    | cap i =>
      simp only [Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces,
          Tile.Construction.Prefix.SealLN.serialTile] at hm
      split_ifs at hm <;> simp only [Option.some.injEq] at hm
      all_goals first
        | assumption
        | (cases hm)
    | west i =>
      simp only [Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces,
          Tile.Construction.Prefix.SealLN.serialTile] at hm
      split_ifs at hm <;> simp only [Option.some.injEq] at hm
      all_goals first
        | assumption
        | (cases hm)
    | head i =>
      simp only [Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces,
          Tile.Construction.Prefix.SealLN.serialTile] at hm
      split_ifs at hm <;> simp only [Option.some.injEq] at hm
      all_goals first
        | assumption
        | (cases hm)
    | fork =>
      simp only [Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces,
          Tile.Construction.Prefix.SealLN.forkTile] at hm
      split_ifs at hm <;> cases hm
  · exact absurd hc (evenSeal_port_off m hl)

/-- **A frame-zero receiver of a class label in the structural Q6E source is a PROBE station or
reset tile, or an even seal tile at the launch label on `zp`.** -/
theorem q6e_fibre_mem (d : Direction 3) (ℓ : String) (hℓ : P5Cls ℓ)
    (x : PhysicalTile 3 String) (hx : x ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre d
        (some ℓ)) :
    x ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      x ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock ∨
      (x ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∧ d = zp ∧ ℓ = evenLaunch) := by
  obtain ⟨hx, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock x).mp hx with
      he | hs | hps | hpr
  · exact absurd hℓ (even_off x he d ℓ hd)
  · obtain ⟨rfl, rfl⟩ := evenSeal_face x hs d ℓ hd hℓ
    exact Or.inr (Or.inr ⟨hs, rfl, rfl⟩)
  · exact Or.inl hps
  · exact Or.inr (Or.inl hpr)

end Tile.Construction.FrameZero.ProbeTailOwnBase

#print axioms Tile.Construction.FrameZero.ProbeTailOwnBase.q6_label_off
#print axioms Tile.Construction.FrameZero.ProbeTailOwnBase.classShaped_base
#print axioms Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem
#print axioms Tile.Construction.FrameZero.ProbeTailOwnBase.q6e_fibre_mem
