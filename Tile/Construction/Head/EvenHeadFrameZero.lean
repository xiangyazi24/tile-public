/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedPresent
import Tile.Construction.FrameZero.ProbeTailOwnClass
import Tile.Construction.Labels.LabelOwnershipR1FrameZero
import Tile.Construction.FrameZero.ReaderDrop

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

namespace Tile.Construction.Head.EvenHeadFrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Labels.Inventory

/-- The exact raw even ordinary-HEAD LN0 output label. -/
def evenHead : String := "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]"

theorem evenHead_eq :
    Tile.Construction.Prefix.Spelling.labelSpell (.north (.ln false .head 0)) = evenHead := rfl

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
abbrev FaceHead (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ ℓ => Head ℓ)

theorem faceHead_union {F G : Tile.Construction.Family.Family String} (hF : FaceHead F)
    (hG : FaceHead G) :
    FaceHead (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceHead_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-! ## Seed block: LEG support/controller roles, the gate predecessor, the
private DROP7 root -/

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_head (l : Tile.Construction.Labels.LegSource.Label) :
    Head (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> simp only [Tile.Construction.Labels.LegSource.spell] <;> even_head_tac

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  even_head_tac

/-- **Seed block.** Every face of the Z10B seed block has a separating head. -/
theorem seed_head : FaceHead Tile.Construction.FrameZero.Seed.family := by
  apply faceHead_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Head l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_head m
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
    unfold Tile.Construction.FrameZero.Seed.predecessorTile
        Tile.Construction.Family.FamiliesSmall.mk at hl
    split_ifs at hl <;> simp only [Option.some.injEq, reduceCtorEq] at hl
    subst l
    exact leg_head .predecessor
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    unfold Tile.Construction.FrameZero.Seed.rootTile Tile.Construction.Family.FamiliesSmall.mk at hl
    split_ifs at hl <;> simp only [Option.some.injEq, reduceCtorEq] at hl
    subst l
    exact root_head

/-! ## DROP block: the old (B0) and private (Q6SER) DROP7 writers -/

section Drop

open Tile.Construction.Prefix.DropSource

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

theorem oldLaunch_head : Head (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  even_head_tac

theorem portLabel_head : Head Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.portLabel]
  even_head_tac

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  even_head_tac

/-- **Old DROP7 writer.** Read off the source fibre lemma: a face label
without a separating head would avoid every writer spelling, so its fibre
would be empty. -/
theorem old_head : FaceHead Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_head g))
    (fun g k hg => hn (hg ▸ bridge_head g k))
    (fun hg => hn (hg ▸ oldLaunch_head))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_head : FaceHead Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_head))
    (fun g hg => hn (hg ▸ private_prefix_head g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_head : FaceHead Tile.Construction.FrameZero.Drop.family :=
  faceHead_union old_head private_head

end Drop

/-! ## Core: odd stations, working reset, return, seal, repaired PROBE -/

/-- Fixed namespace-literal check; this does not enumerate source tiles. -/
private theorem odd_literal_head (p : String) (hp : p ∈
    Tile.Construction.Family.OwnedFrameZero.oddHeads) : Head p := by
  simp only [Tile.Construction.Family.OwnedFrameZero.oddHeads, List.mem_cons, List.not_mem_nil,
      or_false] at hp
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
private theorem probe_literal_head (p : String) (hp : p ∈
    Tile.Construction.FrameZero.ProbeTailOwnClass.HProbe) : Head p := by
  simp only [Tile.Construction.FrameZero.ProbeTailOwnClass.HProbe, List.mem_cons, List.not_mem_nil,
      or_false] at hp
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
private theorem probe_reset_literal_head (p : String)
    (hp : p ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HReset) : Head p := by
  simp only [Tile.Construction.FrameZero.ProbeTailOwnClass.HReset, List.mem_cons, List.not_mem_nil,
      or_false] at hp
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

private theorem p5_literal_head (p : String) (hp : p ∈
    Tile.Construction.FrameZero.ProbeTailOwnClass.HP5) :
    Head p := by
  rcases List.mem_append.mp hp with hp | hp
  · exact probe_literal_head p hp
  · exact probe_reset_literal_head p hp

private theorem of_headIn {H : List String} {l : String}
    (heads : ∀ p ∈ H, Head p) (h : Tile.Construction.Family.OwnedCore.HeadIn H l) : Head l := by
  obtain ⟨p, hp, tail, htail⟩ := h
  obtain ⟨k, c, hk, hc, hne⟩ := heads p hp
  refine ⟨k, c, hk, ?_, hne⟩
  rw [← htail, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
  exact hc

/-- Every actual odd station face has an odd-Q6SER namespace witness. -/
theorem odd_head : FaceHead Tile.Construction.Prefix.OddFamily.stringFamily := by
  apply faceHead_of_stock
  intro t ht e l hl
  obtain ⟨s, b, q, a, ha, rfl⟩ :=
    (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff t).mp ht
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact of_headIn odd_literal_head (Tile.Construction.Family.OwnedPresent.oddPresents s b q a ha e m
      hm)

/-- Both PROBE parities are separated by their PROBE6 state-name namespace. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  of_headIn p5_literal_head (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)

theorem reset_namespace_head (l : String) :
    Head (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  even_head_tac

theorem reset_first_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> even_head_tac

theorem reset_final_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> even_head_tac

theorem reset_edge_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Head (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  even_head_tac

/-- Every working-reset role face has a separating head. -/
theorem reset_role_head (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Head l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_final_head _
      | with_reducible exact reset_edge_head _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_namespace_head _

theorem return_port_head (a : Tile.Construction.Prefix.Return.Port) :
    Head (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;> even_head_tac

theorem seal_port_head (a : Tile.Construction.Prefix.SealLN.Port) :
    Head (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; even_head_tac

/-- **Core.** Every face of each of the six core components has a separating
head; the PROBE repair only appends `#side0` on `yp`. -/
theorem core_head : FaceHead Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · exact odd_head i e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_head r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_head m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_head m
  · exact of_headIn p5_literal_head
      (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn _
        (Tile.Construction.Family.Family.gen_mem_stock
            Tile.Construction.FrameZero.Probe.stationFamily i) e l h)
  · exact of_headIn p5_literal_head
      (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Probe.resetFamily
            i) e l h)

/-- The installed frame decoder keeps source provenance and appends its frame tag. -/
theorem installed_head (j : Fin 4) :
    FaceHead (r5Inventory.family (.z10b j)) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e l
      h
  have hz : Head a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact seed_head k _ a hk
    · exact drop_head k _ a hk
    · exact core_head k _ a hk
  exact hz.append (Tile.Construction.Frames.Frozen.suffix j)

/-- The installed Z10B family, on every face, excludes the even HEAD output
in every independent query frame. -/
theorem installed_face_ne (sourceFrame queryFrame : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ (r5Inventory.family (.z10b sourceFrame)).stock)
    (e : Direction 3) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label queryFrame
      (Tile.Construction.Prefix.Spelling.labelSpell (.north (.ln false .head 0)))) := by
  intro h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hs := installed_head sourceFrame i e _ h
  exact hs.not_target (Tile.Construction.Frames.Frozen.suffix queryFrame)
    (congrArg (fun a => a ++ Tile.Construction.Frames.Frozen.suffix queryFrame) evenHead_eq)

end Tile.Construction.Head.EvenHeadFrameZero

#check Tile.Construction.Head.EvenHeadFrameZero.installed_face_ne
#print axioms Tile.Construction.Head.EvenHeadFrameZero.installed_face_ne
