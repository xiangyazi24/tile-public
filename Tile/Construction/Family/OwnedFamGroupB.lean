/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamHeads
import Tile.Construction.Family.CensusB

/-!
# Stem grammars of SEED, RACE55 and Q6ESTITCH (owned law, group B)

* `seed`: `SEED:` bonds, the DRP launch literal and the TDN12 launch literal (parity `e`, name
  `TDN`), from the registry grammar `Tile.Construction.Labels.LabelOwnershipR1Seed.allows`.
* `race55`: the nine `Race55Source.BaseLabel` constructors, with FINE stems: the guide fork and
  the north launch carry a `PROBE6.` state name, the reset label is `…,terminal]`, the apex edge
  is `c43-r1-edge[R5-apex39,`.
* `q6eStitch`: the constructors of `Tile.Construction.Prefix.Stitch.faces`, with the fine stems
  `c43-r1-Q6SER-working-reset-even[`, `c43-r1-Q6SER-direct-return-even[`, `c43-r1-Q6RET-even[`,
  `c43-r1-Q6SEAL-even[` and the one literal `c43-r1-reset-start[e,Q6SER-complete]` (parity `e`).

All three separate from the odd Q6SER heads `HOdd`.  No stock is inspected.
No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {P : List String} {ℓ : String}
    (h : (P.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn P ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

/-! ## 1. SEED -/

section Seed

open Tile.Construction.Family.Seed

/-- Stems of the seed family: bonds, the DRP launch, the TDN12 launch. -/
def seedStems : List String :=
  ["SEED:", "c43-r1-DRP:north[north17[base,lo[e,e:kDRP.c,3]]]",
   "c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]"]

abbrev SS (l : String) : Prop := StemIn seedStems l

theorem bond_stem (k : Nat) (v : String) (h : bond k = some v) : SS v := by
  simp only [bond, Option.some.injEq] at h
  subst h
  exact stemIn_head _ rfl

theorem launch_stem : SS launch :=
  stemIn_tail (stemIn_head "" (String.append_empty).symm)

theorem rawLaunch_stem (t : Fin 5) : SS (rawLaunch t) := launch_stem.append _

theorem tdnLaunch_stem : SS Tile.Construction.Family.SeedFrozenRoots.tdnLaunch :=
  stemIn_tail (stemIn_tail (stemIn_head "" (String.append_empty).symm))

theorem normalize_stem {x : String} (h : SS x) : SS
    (Tile.Construction.Family.Seed.normalize x) := by
  unfold Tile.Construction.Family.Seed.normalize
  split_ifs
  · exact launch_stem
  · exact launch_stem.append _
  · exact launch_stem.append _
  · exact launch_stem.append _
  · exact h

theorem tile_stem (f : Fin 6 → GluePort Label) (hf : ∀ k v, f k = some v → SS v)
    (q : Direction 3) (v : String) (h : tile f q = some v) : SS v := by
  unfold tile at h
  split_ifs at h <;> exact hf _ _ h

theorem lift_stem (t : PhysicalTile 3 Label) (ht : ∀ q v, t q = some v → SS v)
    (q : Direction 3) (v : String)
    (h : Tile.ATAM.GlueLift.liftTile Tile.Construction.Family.Seed.normalize t q = some v) :
        SS v := by
  rw [Tile.ATAM.GlueLift.liftTile_apply] at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  exact normalize_stem (ht q w hw)

/-- **The seed registry grammar in stem form.** -/
theorem seed_label_stem (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1Seed.allows e l) :
    SS l := by
  have hr : ∀ (p : Fin 5) (m : Fin 16) (x : String), SS x → ∀ q v,
      Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m x q = some v → SS v := by
    intro p m x hx
    refine tile_stem _ ?_
    intro k v hv
    split_ifs at hv <;> first
      | exact bond_stem _ _ hv
      | (cases hv; exact hx)
  rcases h with ⟨p, m, h⟩ | ⟨p, m, t, h⟩ | ⟨m, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · refine lift_stem _ (tile_stem _ ?_) e l h
    intro k v hv
    split_ifs at hv <;> first | exact bond_stem _ _ hv | cases hv
  · refine lift_stem _ (tile_stem _ ?_) e l h
    intro k v hv
    split_ifs at hv <;> first
      | exact bond_stem _ _ hv
      | (cases hv; exact rawLaunch_stem t)
  · refine lift_stem _ (tile_stem _ ?_) e l h
    intro k v hv
    split_ifs at hv <;> first | exact bond_stem _ _ hv | cases hv
  · unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
    split_ifs at h
    · exact hr _ _ _ tdnLaunch_stem e l h
    · exact hr _ _ _ (tdnLaunch_stem.append _) e l h
  · unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
    split_ifs at h
    · exact hr _ _ _ (tdnLaunch_stem.append _) e l h
    · exact hr _ _ _ (tdnLaunch_stem.append _) e l h

theorem seed_grammar : StemGrammar seedStems (Inv.family .seed) := by
  apply stemGrammar_of_gen
  intro i e l h
  exact seed_label_stem e l (Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e l h)

end Seed

/-! ## 2. RACE55 -/

/-- Fine stems of the RACE55 base labels. -/
def race55Stems : List String :=
  ["c43-r1-guide-fork[o,PROBE6.", "c43-r1-guide-fork[e,PROBE6.",
   "c43-r1-reset-start[o,terminal]", "c43-r1-reset-start[e,terminal]",
   "c43-r1-north[north17[base,lo[o,o:kPROBE6.", "c43-r1-north[north17[base,lo[e,e:kPROBE6.",
   "c43-r1-edge[R5-apex39,", "c43-r1-R5-centre-port[]", "c43-r1-win-climb[in]",
   "c43-r1-ret["]

theorem mem_race55_edge : "c43-r1-edge[R5-apex39," ∈ race55Stems := by decide
theorem mem_race55_ret : "c43-r1-ret[" ∈ race55Stems := by decide

/-- **The RACE55 base grammar**, by constructor. -/
theorem race55_base_stem (b : Tile.Construction.Race.Race55Source.BaseLabel) :
    StemIn race55Stems (Tile.Construction.Race.Race55Source.baseSpell b) := by
  cases b with
  | guideFork p => cases p <;> exact stemIn_of_any (by decide)
  | resetTerminal p => cases p <;> exact stemIn_of_any (by decide)
  | launchNorth p => cases p <;> exact stemIn_of_any (by decide)
  | apexEdge p k =>
    have e : ("c43-r1-edge[R5-apex39," : String) =
        "c43-r1-" ++ ("edge" ++ ("[" ++ ("R5-apex39" ++ ","))) := by decide
    refine ⟨_, mem_race55_edge,
      String.intercalate "," [Tile.Construction.Race.Race55Source.parityName p, toString k.val] ++
          "]", ?_⟩
    show Tile.Construction.Labels.SourceSpell.rlab "edge"
        ["R5-apex39", Tile.Construction.Race.Race55Source.parityName p, toString k.val] = _
    rw [Tile.Construction.Seed.RootedNative.rlab_prefix, String.intercalate_cons_cons, e]
    simp only [String.append_assoc]
  | centre => exact stemIn_of_any (by decide)
  | climb => exact stemIn_of_any (by decide)
  | startEdge k =>
    have e : ("c43-r1-ret[" : String) = "c43-r1-" ++ ("ret" ++ "[") := by decide
    refine ⟨_, mem_race55_ret,
      String.intercalate "," [Tile.Construction.Labels.SourceSpell.ChainFamily.start.tupleText,
          toString k.val] ++ "]", ?_⟩
    show Tile.Construction.Labels.SourceSpell.rlab "ret"
        [Tile.Construction.Labels.SourceSpell.ChainFamily.start.tupleText, toString k.val] = _
    rw [Tile.Construction.Seed.RootedNative.rlab_prefix, e]
    simp only [String.append_assoc]
  | aEntry => exact stemIn_of_any (by decide)
  | ainEdge0 => exact stemIn_of_any (by decide)

theorem race55_grammar (j : Fin 4) : StemGrammar race55Stems (Inv.family (.race55 j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨g, _, hl⟩ := Tile.Construction.Labels.LabelOwnershipRace55.installed_sound j i e l h
  have hl0 : l = Tile.Construction.Race.Race55Source.baseSpell g.2 ++
      ("#side" ++ toString g.1.val ++ Tile.Construction.Frames.Frozen.suffix j) := by
    rw [← hl, Tile.Construction.Race.Race55Source.spell, Tile.Construction.Labels.SourceSpell.side,
        Tile.Construction.Labels.SourceSpell.suffix, Tile.Construction.Frames.Frozen.label,
      String.append_assoc]
  rw [hl0]
  exact (race55_base_stem g.2).append _

/-! ## 3. Q6ESTITCH -/

section Stitch

open Tile.Construction.Prefix.Stitch

/-- Fine stems of the Q6E stitch labels. -/
def stitchStems : List String :=
  ["c43-r1-reset-start[e,Q6SER-complete]", "c43-r1-Q6SER-working-reset-even[",
   "c43-r1-Q6SER-direct-return-even[", "c43-r1-Q6RET-even[", "c43-r1-Q6SEAL-even["]

abbrev ST (l : String) : Prop := StemIn stitchStems l

theorem namespaceReset_stem (x : String) : ST (namespaceReset x) :=
  stemIn_tail (stemIn_head (x ++ "]") (by unfold namespaceReset; exact String.append_assoc ..))

theorem firstLabel_stem (p : ResetPhase) : ST (firstLabel p) := by
  cases p with
  | tail => exact stemIn_of_any (by decide)
  | lowerFirst => exact namespaceReset_stem _
  | lowerMiddle => exact namespaceReset_stem _
  | west => exact namespaceReset_stem _
  | head => exact namespaceReset_stem _

theorem finalLabel_stem (p : ResetPhase) : ST (finalLabel p) := by
  cases p with
  | tail => exact namespaceReset_stem _
  | lowerFirst => exact namespaceReset_stem _
  | lowerMiddle => exact namespaceReset_stem _
  | west => exact namespaceReset_stem _
  | head => exact stemIn_of_any (by decide)

theorem edge_stem (p : ResetPhase) (k : Nat) : ST (Tile.Construction.Prefix.Stitch.edge p k) :=
  namespaceReset_stem _

theorem spellEven_stem (m : Tile.Construction.Prefix.Return.Port) :
    ST (Tile.Construction.Prefix.Return.spellEven m) := by
  have hq : ∀ x : String, ST ("c43-r1-Q6RET-even[" ++ x ++ "]") := fun x =>
    stemIn_tail (stemIn_tail (stemIn_tail (stemIn_head (x ++ "]") (String.append_assoc ..))))
  cases m with
  | fromHead => exact stemIn_of_any (by decide)
  | toQ0 => exact stemIn_of_any (by decide)
  | entrance i => exact hq _
  | middle i => exact hq _
  | terminal i => exact hq _
  | forkIn => exact hq _
  | continuePort => exact hq _
  | stopPort => exact hq _

/-- **The stitch source grammar in fine stem form.** -/
theorem stitch_source_stem (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.sourceAllows e l) : ST l := by
  rcases h with ⟨p, i, hr⟩ | ⟨b, hr⟩ | ⟨r, hr⟩ | hr
  · have hmem : l = (if i.val = 0 then firstLabel p else Tile.Construction.Prefix.Stitch.edge p
                                                          (i.val - 1)) ∨
        l = Tile.Construction.Prefix.Stitch.edge p i.val ∨ l = finalLabel p := by
      unfold resetTile at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · rw [hmem]
      split_ifs
      · exact firstLabel_stem p
      · exact edge_stem p _
    · rw [hmem]; exact edge_stem p _
    · rw [hmem]; exact finalLabel_stem p
  · have hmem : l = namespaceReset
        (if b then "c43-r1-reset-tail-fork[e]" else "c43-r1-reset-arrive[e]") ∨
        l = firstLabel (if b then .lowerFirst else .lowerMiddle) ∨ l = firstLabel .head := by
      unfold resetFork at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · rw [hmem]; exact namespaceReset_stem _
    · rw [hmem]; exact firstLabel_stem _
    · rw [hmem]; exact firstLabel_stem _
  · unfold Tile.Construction.Prefix.Return.evenFaces Tile.Construction.Prefix.Return.facesWith at hr
    obtain ⟨m, _, hm⟩ := Option.map_eq_some_iff.mp hr
    rw [← hm]
    exact spellEven_stem m
  · unfold capReentry at hr
    split_ifs at hr with h1 h2 <;> simp only [Option.some.injEq] at hr
    · rw [← hr]; exact stemIn_of_any (by decide)
    · rw [← hr]; exact stemIn_of_any (by decide)

theorem q6eStitch_grammar (j : Fin 4) :
    StemGrammar stitchStems (Inv.family (.q6eStitch j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rw [hl]
  exact stemIn_frame (stitch_source_stem _ x hx) j

end Stitch

/-! ## 4. Separation from the odd Q6SER heads -/

theorem seed_sep_odd : ∀ p ∈ seedStems, Sep p HOdd := by decide
theorem race55_sep_odd : ∀ p ∈ race55Stems, Sep p HOdd := by decide
theorem stitch_sep_odd : ∀ p ∈ stitchStems, Sep p HOdd := by decide

end Tile.Construction.Family.OwnedFamGroupB

#print axioms Tile.Construction.Family.OwnedFamGroupB.seed_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupB.race55_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupB.q6eStitch_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupB.seed_sep_odd
#print axioms Tile.Construction.Family.OwnedFamGroupB.race55_sep_odd
#print axioms Tile.Construction.Family.OwnedFamGroupB.stitch_sep_odd
