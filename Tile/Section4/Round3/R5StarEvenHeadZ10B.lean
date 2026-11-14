/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedG2Present
import Tile.Section4.Round3.P5TOwnClass
import Tile.Section4.U4.R5LabelOwnershipR1Z10B
import Tile.Section4.U4.Z10BStructuralReaderDrop

/-!
# Every actual Z10B source face avoids the even ordinary-HEAD output


A witnessed differing character lies inside a fixed literal target prefix.
The witness survives arbitrary suffixes, so source and query frame indices
are independent. The proof walks all four seed sources, both DROP writers,
and all six actual core components. Repaired PROBE stations and restricted
PROBE resets are handled by their actual source grammar, at both parities.

The finite cases below are the fixed namespace literal lists, never source
role occurrence lists, physical stocks, or catalog indices. Imported checked
namespace facts have existing finite-decision dependencies; see AUDIT.md.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarEvenHeadZ10B

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.U4 Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3

/-- The exact raw even ordinary-HEAD LN0 output label. -/
def evenHead : String := "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]"

theorem evenHead_eq :
    Q6StructuralSpelling.labelSpell (.north (.ln false .head 0)) = evenHead := rfl

/-- A separating character occurs inside the target's fixed prefix. -/
def Head (l : String) : Prop :=
  ∃ k c, k < evenHead.toList.length ∧ l.toList[k]? = some c ∧
    some c ≠ evenHead.toList[k]?

theorem Head.not_target {l : String} (h : Head l) (tail : String) :
    l ≠ evenHead ++ tail := by
  obtain ⟨k, c, hk, hc, hne⟩ := h
  intro heq
  rw [heq, String.toList_append, List.getElem?_append_left hk] at hc
  exact hne hc.symm

theorem Head.append {l : String} (h : Head l) (tail : String) : Head (l ++ tail) := by
  obtain ⟨k, c, hk, hc, hne⟩ := h
  refine ⟨k, c, hk, ?_, hne⟩
  rw [String.toList_append,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

private theorem head_of (l : String) (k : Nat) (hk : k < evenHead.toList.length)
    (hkn : l.toList[k]? ≠ none)
    (hkd : l.toList[k]? ≠ evenHead.toList[k]?) : Head l := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  exact ⟨k, c, hk, hc, fun heq => hkd (hc.trans heq)⟩

private theorem head0 (l : String) (hkn : l.toList[0]? ≠ none)
    (hkd : l.toList[0]? ≠ some 'c') : Head l :=
  head_of l 0 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[0]? = some 'c' from rfl]; exact hkd)

private theorem head7 (l : String) (hkn : l.toList[7]? ≠ none)
    (hkd : l.toList[7]? ≠ some 'n') : Head l :=
  head_of l 7 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[7]? = some 'n' from rfl]; exact hkd)

private theorem head21 (l : String) (hkn : l.toList[21]? ≠ none)
    (hkd : l.toList[21]? ≠ some 'b') : Head l :=
  head_of l 21 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[21]? = some 'b' from rfl]; exact hkd)

private theorem head26 (l : String) (hkn : l.toList[26]? ≠ none)
    (hkd : l.toList[26]? ≠ some 'l') : Head l :=
  head_of l 26 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[26]? = some 'l' from rfl]; exact hkd)

private theorem head27 (l : String) (hkn : l.toList[27]? ≠ none)
    (hkd : l.toList[27]? ≠ some 'n') : Head l :=
  head_of l 27 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[27]? = some 'n' from rfl]; exact hkd)

private theorem head29 (l : String) (hkn : l.toList[29]? ≠ none)
    (hkd : l.toList[29]? ≠ some 'e') : Head l :=
  head_of l 29 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[29]? = some 'e' from rfl]; exact hkd)

private theorem head34 (l : String) (hkn : l.toList[34]? ≠ none)
    (hkd : l.toList[34]? ≠ some 'Q') : Head l :=
  head_of l 34 (by simp [evenHead]) hkn
    (by rw [show evenHead.toList[34]? = some 'Q' from rfl]; exact hkd)

macro "even_head_tac" : tactic => `(tactic| first
  | (apply head0 <;> (simp [String.toList_append]; done))
  | (apply head7 <;> (simp [String.toList_append]; done))
  | (apply head21 <;> (simp [String.toList_append]; done))
  | (apply head26 <;> (simp [String.toList_append]; done))
  | (apply head27 <;> (simp [String.toList_append]; done))
  | (apply head29 <;> (simp [String.toList_append]; done))
  | (apply head34 <;> (simp [String.toList_append]; done)))

/-- Face labels of a family all have a character separating them from the even HEAD label. -/
abbrev FaceHead (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Head ℓ)

theorem faceHead_union {F G : Family String} (hF : FaceHead F) (hG : FaceHead G) :
    FaceHead (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceHead_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

/-! ## Seed block: LEG support/controller roles, the gate predecessor, the
private DROP7 root -/

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_head (l : LegStructuralSource.Label) : Head (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> simp only [LegStructuralSource.spell] <;> even_head_tac

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  even_head_tac

/-- **Seed block.** Every face of the Z10B seed block has a separating head. -/
theorem seed_head : FaceHead Z10BStructuralSeed.family := by
  apply faceHead_of_stock
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      Head l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_head m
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
    unfold Z10BStructuralSeed.predecessorTile FamiliesSmall.mk at hl
    split_ifs at hl <;> simp only [Option.some.injEq, reduceCtorEq] at hl
    subst l
    exact leg_head .predecessor
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    unfold Z10BStructuralSeed.rootTile FamiliesSmall.mk at hl
    split_ifs at hl <;> simp only [Option.some.injEq, reduceCtorEq] at hl
    subst l
    exact root_head

/-! ## DROP block: the old (B0) and private (Q6SER) DROP7 writers -/

section Drop

open Q6StructuralDropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` (separated at position 7) or
`DRP7:…` (separated at position 0). -/
theorem prefix_head (g : String) : Head (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · even_head_tac
  · even_head_tac

theorem bridge_head (g : String) (k : Nat) : Head (bridgeLabel g k) := by
  simp only [bridgeLabel]
  even_head_tac

theorem oldLaunch_head : Head (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  even_head_tac

theorem portLabel_head : Head DRPString.portLabel := by
  simp only [DRPString.portLabel]
  even_head_tac

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  even_head_tac

/-- **Old DROP7 writer.** Read off the source fibre lemma: a face label
without a separating head would avoid every writer spelling, so its fibre
would be empty. -/
theorem old_head : FaceHead Z10BStructuralDrop.oldFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_head g))
    (fun g k hg => hn (hg ▸ bridge_head g k))
    (fun hg => hn (hg ▸ oldLaunch_head))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_head : FaceHead Z10BStructuralDrop.privateFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_head))
    (fun g hg => hn (hg ▸ private_prefix_head g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_head : FaceHead Z10BStructuralDrop.family :=
  faceHead_union old_head private_head

end Drop

/-! ## Core: odd stations, working reset, return, seal, repaired PROBE -/

/-- Fixed namespace-literal check; this does not enumerate source tiles. -/
private theorem odd_literal_head (p : String) (hp : p ∈ OwnedZ10B.oddHeads) : Head p := by
  simp only [OwnedZ10B.oddHeads, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact head27 _ (by simp) (by simp)
  · exact head29 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head0 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)

/-- Fixed namespace-literal check; this does not enumerate source tiles. -/
private theorem probe_literal_head (p : String) (hp : p ∈ P5TOwnClass.HProbe) : Head p := by
  simp only [P5TOwnClass.HProbe, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact head27 _ (by simp) (by simp)
  · exact head29 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head27 _ (by simp) (by simp)
  · exact head34 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head26 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)

/-- Fixed namespace-literal check; this does not enumerate source tiles. -/
private theorem probe_reset_literal_head (p : String) (hp : p ∈ P5TOwnClass.HReset) : Head p := by
  simp only [P5TOwnClass.HReset, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)
  · exact head7 _ (by simp) (by simp)

private theorem p5_literal_head (p : String) (hp : p ∈ P5TOwnClass.HP5) :
    Head p := by
  rcases List.mem_append.mp hp with hp | hp
  · exact probe_literal_head p hp
  · exact probe_reset_literal_head p hp

private theorem of_headIn {H : List String} {l : String}
    (heads : ∀ p ∈ H, Head p) (h : OwnedCore.HeadIn H l) : Head l := by
  obtain ⟨p, hp, tail, htail⟩ := h
  obtain ⟨k, c, hk, hc, hne⟩ := heads p hp
  refine ⟨k, c, hk, ?_, hne⟩
  rw [← htail, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
  exact hc

/-- Every actual odd station face has an odd-Q6SER namespace witness. -/
theorem odd_head : FaceHead Q6StructuralOddFamily.stringFamily := by
  apply faceHead_of_stock
  intro t ht e l hl
  obtain ⟨s, b, q, a, ha, rfl⟩ :=
    (Q6StructuralOddFamily.mem_stringFamily_stock_iff t).mp ht
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact of_headIn odd_literal_head (OwnedG2Present.oddPresents s b q a ha e m hm)

/-- Both PROBE parities are separated by their PROBE6 state-name namespace. -/
theorem probe_label_head (l : Q6StructuralProbeReader.Label) :
    Head (Q6StructuralProbeReader.labelSpell l) :=
  of_headIn p5_literal_head (P5TOwnClass.probe_headIn l)

theorem reset_namespace_head (l : String) :
    Head (Q6StructuralWorkingReset.namespaceReset l) := by
  dsimp only [Q6StructuralWorkingReset.namespaceReset]
  even_head_tac

theorem reset_first_head (a : Q6StructuralStitch.ResetPhase) :
    Head (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.firstLabel,
    Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.namespaceReset] <;> even_head_tac

theorem reset_final_head (a : Q6StructuralStitch.ResetPhase) :
    Head (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.finalLabel,
    Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset] <;> even_head_tac

theorem reset_edge_head (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    Head (Q6StructuralWorkingReset.edge a k) := by
  dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]
  even_head_tac

/-- Every working-reset role face has a separating head. -/
theorem reset_role_head (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Q6StructuralWorkingReset.faces r e = some l) : Head l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_final_head _
      | with_reducible exact reset_edge_head _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_namespace_head _

theorem return_port_head (a : Q6StructuralReturn.Port) :
    Head (Q6StructuralReturn.spell a) := by
  cases a <;> dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab] <;> even_head_tac

theorem seal_port_head (a : Q6StructuralSealLN.Port) :
    Head (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]; even_head_tac

/-- **Core.** Every face of each of the six core components has a separating
head; the PROBE repair only appends `#side0` on `yp`. -/
theorem core_head : FaceHead Z10BStructuralCore.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · exact odd_head i e l h
  · obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_head r e l h
  · obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_head m
  · obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_head m
  · exact of_headIn p5_literal_head
      (P5TOwnClass.station_headIn _
        (Family.gen_mem_stock Z10BStructuralProbe.stationFamily i) e l h)
  · exact of_headIn p5_literal_head
      (P5TOwnClass.reset_headIn _
        (Family.gen_mem_stock Z10BStructuralProbe.resetFamily i) e l h)

/-- **The complete Z10B source base.** -/
theorem base_head : FaceHead Z10BStructural.base :=
  faceHead_union seed_head (faceHead_union drop_head core_head)


/-- The installed frame decoder keeps source provenance and appends its frame tag. -/
theorem installed_head (j : Fin 4) :
    FaceHead (r5Inventory.family (.z10b j)) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := R5LabelOwnershipR1Z10B.installed_sound j i e l h
  have hz : Head a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact seed_head k _ a hk
    · exact drop_head k _ a hk
    · exact core_head k _ a hk
  exact hz.append (FrozenFrames.suffix j)

/-- An arbitrary source suffix and arbitrary query suffix remain disjoint. -/
theorem base_face_append_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructural.base.stock) (e : Direction 3) (l : String)
    (hl : t e = some l) (sourceSuffix querySuffix : String) :
    l ++ sourceSuffix ≠
      Q6StructuralSpelling.labelSpell (.north (.ln false .head 0)) ++ querySuffix := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  rw [evenHead_eq]
  exact ((base_head i e l hl).append sourceSuffix).not_target querySuffix

/-- Complete actual base exclusion, with an independent frozen query frame. -/
theorem base_face_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructural.base.stock) (e : Direction 3) (queryFrame : Fin 4) :
    t e ≠ some (FrozenFrames.label queryFrame
      (Q6StructuralSpelling.labelSpell (.north (.ln false .head 0)))) := by
  intro h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  have hs := base_head i e _ h
  exact hs.not_target (FrozenFrames.suffix queryFrame)
    (congrArg (fun a => a ++ FrozenFrames.suffix queryFrame) evenHead_eq)

/-- Every source-frame tile avoids the target in every independently chosen frame. -/
theorem framed_base_face_ne (sourceFrame queryFrame : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ Z10BStructural.base.stock)
    (e : Direction 3) :
    FrozenFrames.tile sourceFrame t e ≠ some (FrozenFrames.label queryFrame
      (Q6StructuralSpelling.labelSpell (.north (.ln false .head 0)))) := by
  intro h
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
  exact base_face_append_ne t ht _ l hl
    (FrozenFrames.suffix sourceFrame) (FrozenFrames.suffix queryFrame) he

/-- The installed Z10B family, on every face, excludes the even HEAD output
in every independent query frame. -/
theorem installed_face_ne (sourceFrame queryFrame : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ (r5Inventory.family (.z10b sourceFrame)).stock)
    (e : Direction 3) :
    t e ≠ some (FrozenFrames.label queryFrame
      (Q6StructuralSpelling.labelSpell (.north (.ln false .head 0)))) := by
  intro h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  have hs := installed_head sourceFrame i e _ h
  exact hs.not_target (FrozenFrames.suffix queryFrame)
    (congrArg (fun a => a ++ FrozenFrames.suffix queryFrame) evenHead_eq)

end Tile.Section4.Round3.R5StarEvenHeadZ10B

#check Tile.Section4.Round3.R5StarEvenHeadZ10B.base_face_ne
#check Tile.Section4.Round3.R5StarEvenHeadZ10B.framed_base_face_ne
#check Tile.Section4.Round3.R5StarEvenHeadZ10B.installed_face_ne
#print axioms Tile.Section4.Round3.R5StarEvenHeadZ10B.base_face_ne
#print axioms Tile.Section4.Round3.R5StarEvenHeadZ10B.framed_base_face_ne
#print axioms Tile.Section4.Round3.R5StarEvenHeadZ10B.installed_face_ne
