/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5TOwnClass
public import Tile.Section4.U4.Z10BStructuralBase
public import Tile.Section4.U4.Z10BStructuralReaderDrop
public import Tile.Section4.Round3.Q6eTypedFamily
public import Tile.Section4.Round3.OwnedSpellInjChars
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
# The owners of the P5 class inside the frame-zero sources (P5T, step 5, part (iii), first half)

Inside the Z10B source `Z10BStructural.base` and the structural Q6E source
`R5Q6Lo3Q6EStructural.sourceBase`, only the PROBE station and PROBE reset components present a
label of the P5 class `HP5` (`P5TOwnClass`), with one designed exception: the seal heads
(odd seal in Z10B, even seal in Q6E) launch the next PROBE row across `zp` with the PROBE head
label.  Every other component (seed legs and root, DROP7, the odd Q6SER stations, the working
reset, the periodic return, the even station, the other seal ports) spells a literal stem
prefix-incomparable with every head of `HP5` (`sep_tac`: a decided `Sep` on short literals).

The Q6SER labels, the seed legs and the even seal ports are compared at the character level
instead (`not_cls_list`, `not_cls_append`): the heads are read through
`HP5c = HP5.map String.toList`, a typed Q6SER label through its character grammar
`OwnedSpellInjChars.labelChars` with the state name replaced by its root `Q6SER.`, and the
kernel finds the first differing character.

* `q6_label_off`: no Q6SER typed label (either parity) is in the class;
* `seed_off`, `drop_off`, `odd_off`, `wreset_off`, `return_off`, `seal_face`, `even_off`,
  `evenSeal_face`: the component walks;
* `classShaped_base`: the class labels of the Z10B source are unframed (the input of
  `P5TOwnFibre.recv_z10b`);
* `base_fibre_mem`, `q6e_fibre_mem`: **a frame-zero receiver of a class label is a PROBE station
  or reset tile, or a seal tile at the launch label on `zp`.**

No stock is enumerated.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TOwnBase

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Section4.U4
open Tile.Section4.Round3.P5TOwnStrings
open Tile.Section4.Round3.P5TOwnClass
open Tile.Section4.Round3.P5TOwnFibre (ClassShaped)

/-! ## 1. Separation: `p5_sep_tac` of `P5TOwnStrings`, and the character-level test -/

macro "sep_tac" : tactic => `(tactic| p5_sep_tac)

/-- The heads of the class as character lists. -/
def HP5c : List (List Char) := HP5.map String.toList

/-- A label whose character list no head is a prefix of is outside the class. -/
theorem not_cls_list {ℓ : String} {L : List Char} (hl : ℓ.toList = L)
    (h : HP5c.all (fun c => !c.isPrefixOf L) = true) : ¬ P5Cls ℓ := by
  rintro ⟨hd, hmem, hpre⟩
  have h1 := List.all_eq_true.mp h hd.toList (List.mem_map.mpr ⟨hd, hmem, rfl⟩)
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
  have h1 := List.all_eq_true.mp h hd.toList (List.mem_map.mpr ⟨hd, hmem, rfl⟩)
  rw [String.toList_append] at hpre
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append a.toList b.toList) with
    h' | h'
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
    simp at h1
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
    simp at h1

/-! ## 2. The Q6SER labels -/

section Q6SER

open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralSpelling

/-- Every Q6SER state name begins with `Q6SER.`, at the character level. -/
theorem q6_nameChars_stem (s : State) :
    ∃ r : List Char, OwnedSpellInjChars.nameChars s = chars% "Q6SER." ++ r := by
  cases s <;> exact ⟨_, rfl⟩

/-- Pass to the character grammar, unfold it, put the state-name root `hr` in place of the
state name, and let the kernel find the first character that differs from every head. -/
macro "q6_tac" hr:ident : tactic =>
  `(tactic| (rewrite [OwnedSpellInjChars.labelSpell_eq]
             apply not_cls_ofList
             dsimp only [OwnedSpellInjChars.labelChars, OwnedSpellInjChars.northPortChars,
               OwnedSpellInjChars.northBaseChars, OwnedSpellInjChars.stateChars,
               OwnedSpellInjChars.transitionChars, OwnedSpellInjChars.guidePortChars,
               OwnedSpellInjChars.resetKeyChars]
             rewrite [$hr:ident]
             kernel_rfl))

/-- The same for a label without a state name before its first difference. -/
macro "q6_tac0" : tactic =>
  `(tactic| (rewrite [OwnedSpellInjChars.labelSpell_eq]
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
def Off (F : Family String) : Prop :=
  ∀ τ ∈ F.stock, ∀ (e : Direction 3) (l : String), τ e = some l → ¬ P5Cls l

/-! ### Seed -/

theorem leg_off (l : LegStructuralSource.Label) : ¬ P5Cls (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> exact not_cls_str (by kernel_rfl)

theorem root_off : ¬ P5Cls Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  sep_tac

theorem seed_off : Off Z10BStructuralSeed.family := by
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      ¬ P5Cls l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_off m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Z10BStructuralSeed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_off .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_off)

/-! ### DROP7 -/

section Drop

open Tile.Section4.Round3.Q6StructuralDropSource

theorem prefix_off (g : String) : ¬ P5Cls (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs <;> sep_tac

theorem bridge_off (g : String) (k : Nat) : ¬ P5Cls (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  sep_tac

theorem oldLaunch_off : ¬ P5Cls (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  sep_tac

theorem private_prefix_off (g : String) : ¬ P5Cls ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  sep_tac

theorem portLabel_off : ¬ P5Cls DRPString.portLabel := by
  unfold DRPString.portLabel
  sep_tac

theorem old_off : Off Z10BStructuralDrop.oldFamily := by
  intro τ hτ e l hl hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => by subst hg; exact prefix_off g hn)
    (fun g k hg => by subst hg; exact bridge_off g k hn)
    (fun hg => by subst hg; exact oldLaunch_off hn)] at hm
  exact Finset.notMem_empty _ hm

theorem private_off : Off Z10BStructuralDrop.privateFamily := by
  intro τ hτ e l hl hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => by subst hg; exact portLabel_off hn)
    (fun g hg => by subst hg; exact private_prefix_off g hn)] at hm
  exact Finset.notMem_empty _ hm

theorem drop_off : Off Z10BStructuralDrop.family := by
  intro τ hτ e l hl
  rw [Z10BStructuralDrop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_off τ h e l hl
  · exact private_off τ h e l hl

end Drop

/-! ### The odd stations -/

theorem odd_off : Off Q6StructuralOddFamily.stringFamily := by
  intro τ hτ e l h
  obtain ⟨s, b, q, a, -, rfl⟩ := (Q6StructuralOddFamily.mem_stringFamily_stock_iff τ).mp hτ
  change (a e).map Q6StructuralSpelling.labelSpell = some l at h
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact q6_label_off m

/-! ### The working reset -/

section WorkingReset

open Tile.Section4.Round3.Q6StructuralWorkingReset

theorem namespace_off (l : String) : ¬ P5Cls (namespaceReset l) := by
  dsimp only [namespaceReset]
  sep_tac

theorem resetEntry_off : ¬ P5Cls resetEntry := by
  unfold resetEntry
  sep_tac

theorem returnEntry_off : ¬ P5Cls returnEntry := by
  unfold returnEntry
  sep_tac

theorem first_off (a : Q6StructuralStitch.ResetPhase) : ¬ P5Cls (firstLabel a) := by
  cases a <;> dsimp only [firstLabel, namespaceReset, resetEntry] <;> sep_tac

theorem final_off (a : Q6StructuralStitch.ResetPhase) : ¬ P5Cls (finalLabel a) := by
  cases a <;> dsimp only [finalLabel, namespaceReset, returnEntry] <;> sep_tac

theorem edge_off (a : Q6StructuralStitch.ResetPhase) (k : Nat) : ¬ P5Cls (edge a k) := by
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

theorem wreset_off : Off Q6StructuralWorkingReset.family := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := recipe.gen_surjective i
  change recipe.gen i e = some l at h
  rw [← hr] at h
  exact reset_role_off r e l h

end WorkingReset

/-! ### The periodic return -/

theorem return_port_off (a : Q6StructuralReturn.Port) : ¬ P5Cls (Q6StructuralReturn.spell a) := by
  cases a <;> dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab] <;> sep_tac

theorem return_off : Off Q6StructuralReturn.family := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
  change Q6StructuralReturn.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at h
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact return_port_off m

/-! ### The odd seal: every port but the launch is off; the launch sits on `zp` -/

/-- The PROBE launch label the odd seal head emits (even parity, state `HEAD`). -/
abbrev oddLaunch : String := Q6StructuralProbeReader.labelSpell (.north (.lo false .head 3))

theorem seal_port_off (p : Q6StructuralSealLN.Port) (hp : p ≠ .launch) :
    ¬ P5Cls (Q6StructuralSealLN.spell p) := by
  cases p
  case launch => exact absurd rfl hp
  all_goals
    (dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]
     sep_tac)

/-- A typed seal face is the launch only on `zp`. -/
theorem seal_launch_zp (r : Q6StructuralSealLN.Role) (e : Direction 3)
    (h : Q6StructuralSealLN.typedFaces r e = some .launch) : e = zp := by
  cases r with
  | cap i =>
    simp only [Q6StructuralSealLN.typedFaces, Q6StructuralSealLN.capTile,
      Q6StructuralSealLN.serialTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals first
      | assumption
      | (cases h)
  | west i =>
    simp only [Q6StructuralSealLN.typedFaces, Q6StructuralSealLN.serialTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals first
      | assumption
      | (cases h)
  | head i =>
    simp only [Q6StructuralSealLN.typedFaces, Q6StructuralSealLN.serialTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals first
      | assumption
      | (cases h)
  | fork =>
    simp only [Q6StructuralSealLN.typedFaces, Q6StructuralSealLN.forkTile] at h
    split_ifs at h <;> cases h

/-- **The odd seal**: a class label on a seal tile is the launch, on `zp`. -/
theorem seal_face (τ : PhysicalTile 3 String) (hτ : τ ∈ Q6StructuralSealLN.family.stock)
    (e : Direction 3) (l : String) (h : τ e = some l) (hc : P5Cls l) :
    e = zp ∧ l = oddLaunch := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
  change Q6StructuralSealLN.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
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
  · rw [Z10BStructuralCore.mem_core_stock] at hcore
    rcases hcore with hodd | hreset | hret | hseal | hps | hpr
    · exact absurd hc (odd_off y hodd d m hm)
    · exact absurd hc (wreset_off y hreset d m hm)
    · exact absurd hc (return_off y hret d m hm)
    · obtain ⟨-, rfl⟩ := seal_face y hseal d m hm hc
      exact Closed.unframed (Q6ESourceLabels.probeSpell_shaped _).2
    · exact (station_shaped y hps d m hm).unframed
    · exact (reset_shaped y hpr d m hm).unframed

/-- **A frame-zero receiver of a class label in the Z10B source is a PROBE station or reset
tile, or a seal tile at the launch label on `zp`.** -/
theorem base_fibre_mem (d : Direction 3) (ℓ : String) (hℓ : P5Cls ℓ)
    (x : PhysicalTile 3 String) (hx : x ∈ Z10BStructural.base.fibre d (some ℓ)) :
    x ∈ Z10BStructuralProbe.stationFamily.stock ∨
      x ∈ Z10BStructuralProbe.resetFamily.stock ∨
      (x ∈ Q6StructuralSealLN.family.stock ∧ d = zp ∧ ℓ = oddLaunch) := by
  obtain ⟨hx, hd⟩ := Family.mem_fibre.mp hx
  rw [Z10BStructural.mem_base_stock] at hx
  rcases hx with hseed | hdrop | hcore
  · exact absurd hℓ (seed_off x hseed d ℓ hd)
  · exact absurd hℓ (drop_off x hdrop d ℓ hd)
  · rw [Z10BStructuralCore.mem_core_stock] at hcore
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

open Tile.Section4.Round3.Q6StructuralEvenStation

theorem backwriteIn_off : ¬ P5Cls backwriteIn := by
  unfold backwriteIn
  sep_tac

theorem backwriteResume_off : ¬ P5Cls backwriteResume := by
  unfold backwriteResume
  sep_tac

theorem backwriteEdge_off (i : Nat) : ¬ P5Cls (backwriteEdge i) := by
  dsimp only [backwriteEdge]
  sep_tac

theorem evenSpell_off (l : Q6StructuralReader.Label) : ¬ P5Cls (evenSpell l) := by
  cases l
  case backwriteIn => exact backwriteIn_off
  case backwriteResume => exact backwriteResume_off
  all_goals exact q6_label_off _

theorem spellTile_off (t : PhysicalTile 3 Q6StructuralReader.Label) (e : Direction 3)
    (ℓ : String) (h : spellTile t e = some ℓ) : ¬ P5Cls ℓ := by
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_off l

/-- No face label of an even station piece is in the class (the walk of
`Q6ESourceLabels.stationPiece_shaped`). -/
theorem stationPiece_off (s : Q6StructuralState.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q, t) ∈ stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : ¬ P5Cls ℓ := by
  simp only [stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_off t0 e ℓ h
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (Q6eTypedEven.mem_ite_nil hm)
    cases he
    exact Q6eTypedEven.detour_cases (fun ℓ => ¬ P5Cls ℓ) backwriteIn_off
      backwriteResume_off backwriteEdge_off i e ℓ h
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_off t0 e ℓ h

/-- **The even station** presents no class label. -/
theorem even_off : Off Q6StructuralEvenStation.family := by
  intro t ht e ℓ h
  change t ∈ Q6StructuralEvenStation.recipe.family.stock at ht
  rw [Q6StructuralIndex.Recipe.family_stock, Q6StructuralIndex.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ stationPiece i.1.1 i.1.2 := List.getElem_mem i.2.isLt
  exact stationPiece_off i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

end Even

/-- The PROBE launch label the even seal head emits (odd parity, state `HEAD`). -/
abbrev evenLaunch : String := Q6StructuralProbeReader.labelSpell (.north (.lo true .head 3))

theorem evenSeal_port_off (p : Q6StructuralSealLN.Port) (hp : p ≠ .launch) :
    ¬ P5Cls (R5Q6Lo3Q6EStructural.sealSpell p) := by
  cases p
  case launch => exact absurd rfl hp
  case edge ph i =>
    dsimp only [R5Q6Lo3Q6EStructural.sealSpell]
    simp only [String.append_assoc]
    exact not_cls_append (by kernel_rfl)
  all_goals exact not_cls_str (by kernel_rfl)

/-- **The even seal**: a class label on a retained seal tile is the launch, on `zp`. -/
theorem evenSeal_face (τ : PhysicalTile 3 String)
    (hτ : τ ∈ R5Q6Lo3Q6EStructural.sealFamily.stock)
    (e : Direction 3) (l : String) (h : τ e = some l) (hc : P5Cls l) :
    e = zp ∧ l = evenLaunch := by
  obtain ⟨r, rfl⟩ := Family.mem_stock.mp hτ
  change (R5Q6Lo3Q6EStructural.sealTypedFaces r e).map R5Q6Lo3Q6EStructural.sealSpell =
    some l at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  by_cases hl : m = .launch
  · subst hl
    refine ⟨?_, rfl⟩
    cases r with
    | cap i =>
      simp only [R5Q6Lo3Q6EStructural.sealTypedFaces, Q6StructuralSealLN.serialTile] at hm
      split_ifs at hm <;> simp only [Option.some.injEq] at hm
      all_goals first
        | assumption
        | (cases hm)
    | west i =>
      simp only [R5Q6Lo3Q6EStructural.sealTypedFaces, Q6StructuralSealLN.serialTile] at hm
      split_ifs at hm <;> simp only [Option.some.injEq] at hm
      all_goals first
        | assumption
        | (cases hm)
    | head i =>
      simp only [R5Q6Lo3Q6EStructural.sealTypedFaces, Q6StructuralSealLN.serialTile] at hm
      split_ifs at hm <;> simp only [Option.some.injEq] at hm
      all_goals first
        | assumption
        | (cases hm)
    | fork =>
      simp only [R5Q6Lo3Q6EStructural.sealTypedFaces, Q6StructuralSealLN.forkTile] at hm
      split_ifs at hm <;> cases hm
  · exact absurd hc (evenSeal_port_off m hl)

/-- **A frame-zero receiver of a class label in the structural Q6E source is a PROBE station or
reset tile, or an even seal tile at the launch label on `zp`.** -/
theorem q6e_fibre_mem (d : Direction 3) (ℓ : String) (hℓ : P5Cls ℓ)
    (x : PhysicalTile 3 String) (hx : x ∈ R5Q6Lo3Q6EStructural.sourceBase.fibre d (some ℓ)) :
    x ∈ Z10BStructuralProbe.stationFamily.stock ∨
      x ∈ Z10BStructuralProbe.resetFamily.stock ∨
      (x ∈ R5Q6Lo3Q6EStructural.sealFamily.stock ∧ d = zp ∧ ℓ = evenLaunch) := by
  obtain ⟨hx, hd⟩ := Family.mem_fibre.mp hx
  rcases (Q6eTypedFamily.mem_base_stock x).mp hx with he | hs | hps | hpr
  · exact absurd hℓ (even_off x he d ℓ hd)
  · obtain ⟨rfl, rfl⟩ := evenSeal_face x hs d ℓ hd hℓ
    exact Or.inr (Or.inr ⟨hs, rfl, rfl⟩)
  · exact Or.inl hps
  · exact Or.inr (Or.inl hpr)

end Tile.Section4.Round3.P5TOwnBase

#print axioms Tile.Section4.Round3.P5TOwnBase.q6_label_off
#print axioms Tile.Section4.Round3.P5TOwnBase.classShaped_base
#print axioms Tile.Section4.Round3.P5TOwnBase.base_fibre_mem
#print axioms Tile.Section4.Round3.P5TOwnBase.q6e_fibre_mem
