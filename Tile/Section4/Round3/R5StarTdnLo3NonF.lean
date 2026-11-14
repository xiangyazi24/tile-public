/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmStationRegistration
import Tile.Section4.U4.R5LabelOwnershipR1Seed
import Tile.Section4.U4.R5LabelOwnershipR1Z10B
import Tile.Section4.U4.Q6ESourceLabels
import Tile.Section4.U4.TdnStructuralCore

/-!
the source analysis: original non-F catalogue exclusion for TDN LO3 at zm.
Source pin: 2e03d6067f6f31638651478071a1ea5a0f982d3c.

The endpoint retains the original family, same full physical tile, all
installed passes, both parities, arbitrary query frame and actual zm face.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdnLo3NonF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open OwnedCore OwnedFamHeads OwnedFamGroupA
  OwnedFamGroupB OwnedFamRet OwnedFamCbp
open P5TOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)

/-- The original LO3 prefix stops before the arbitrary pass number. -/
def lo3Head (p : Bool) : String :=
  if p then "c43-r1-north[north17[base,lo[o,o:kTDN."
  else "c43-r1-north[north17[base,lo[e,e:kTDN."

/-- Normalize the original serializer only. The pass and frame remain
symbolic, and the renderer appends the actual query-frame suffix. -/
theorem lo3_prefix (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    (lo3Head p).toList <+:
      (FrozenFrames.label f (TdnStructuralCore.lo j p 3)).toList := by
  cases p <;>
    (dsimp only [lo3Head, FrozenFrames.label, TdnStructuralCore.lo,
      TdnStructuralCore.northBase, TdnStructuralCore.stateName,
      TdnStructuralCore.passName, TdnStructuralCore.parityName]
     simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
       String.reduceAppend]
     repeat (first
       | (closed_goal; decide)
       | apply Q6ESourceLabels.prefix_append_str))

private def heads : List String := [lo3Head false, lo3Head true]

private abbrev Ns (l : String) : Prop := HeadIn heads l

private theorem framed_head (j : TdnStructuralCore.Pass) (p : Bool)
    (f : Fin 4) :
    Ns (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) :=
  ⟨lo3Head p, by cases p <;> simp [heads], lo3_prefix j p f⟩

/-- Character-list comparison of the existing literal source heads.
The equality binders retain their connection to the original grammars. -/
private def SepChars (P H : List (List Char)) : Prop :=
  ∀ s ∈ P, ∀ h ∈ H, ¬ s <+: h ∧ ¬ h <+: s

private instance (P H : List (List Char)) : Decidable (SepChars P H) := by
  unfold SepChars
  infer_instance

private theorem sep_chars_sound {P H : List String}
    {PC HC : List (List Char)}
    (hp : P.map String.toList = PC) (hh : H.map String.toList = HC)
    (sep : SepChars PC HC) : ∀ s ∈ P, Sep s H := by
  intro s hs h hH
  apply sep s.toList _ h.toList _
  · rw [← hp]
    exact List.mem_map_of_mem hs
  · rw [← hh]
    exact List.mem_map_of_mem hH

/-- The checked TDM catalogue's literal-head proof construction, specialized
to the two original TDN LO3 prefixes. Only existing literal head lists
are read; the emitted proof uses Eq.refl and the ordinary decidable proof. -/
elab "lo3_sep_chars " p:term : tactic => do
  let ps ← Lean.Elab.Term.elabTerm p
    (some (Lean.mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``String)))
  let hs := Lean.mkConst ``heads
  let rec chars (fuel : Nat) (xs : Lean.Expr) :
      Lean.Meta.MetaM (List (List Char)) := do
    match fuel with
    | 0 => throwError "literal source-head traversal bound"
    | fuel + 1 =>
        let xs ← Lean.Meta.whnf xs
        if xs.isAppOf ``List.nil then return []
        unless xs.isAppOfArity ``List.cons 3 do
          throwError "expected literal head list"
        let args := xs.getAppArgs
        let lit ← Lean.Meta.whnf args[1]!
        let some value := Lean.Meta.getStringValue? lit
          | throwError "expected original literal head, got {lit}"
        return value.toList :: (← chars fuel args[2]!)
  let pc := Lean.toExpr (← chars 128 ps)
  let hc := Lean.toExpr (← chars 128 hs)
  let proof ← Lean.Meta.mkDecideProof
    (Lean.mkApp2 (Lean.mkConst ``SepChars) pc hc)
  let bound := Lean.mkApp7 (Lean.mkConst ``sep_chars_sound) ps hs pc hc
    (← Lean.Meta.mkEqRefl pc) (← Lean.Meta.mkEqRefl hc) proof
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign bound
  Lean.Elab.Tactic.replaceMainGoal []

/-- Internal source prefix certificate, stable under actual suffixing. -/
private def Away (l : String) : Prop :=
  ∃ s rest, Sep s heads ∧ l = s ++ rest

private theorem Away.literal {l : String} (h : Sep l heads) : Away l :=
  ⟨l, "", h, (String.append_empty).symm⟩

private theorem Away.append {l : String} (h : Away l) (x : String) :
    Away (l ++ x) := by
  obtain ⟨s, rest, hs, rfl⟩ := h
  exact ⟨s, rest ++ x, hs, String.append_assoc⟩

private theorem Away.outside {l : String} (h : Away l) : ¬ Ns l := by
  obtain ⟨s, rest, hs, rfl⟩ := h
  exact not_headIn_of_sep hs

private theorem Away.of_head {H : List String} {l : String}
    (sep : ∀ s ∈ H, Sep s heads) (h : HeadIn H l) : Away l := by
  obtain ⟨s, hs, hpre⟩ := h
  obtain ⟨tail, htail⟩ := hpre
  exact ⟨s, String.ofList tail, sep s hs,
    by apply String.toList_injective; simpa using htail.symm⟩

macro "lo3_foreign_stem" : tactic =>
  `(tactic| repeat (first
    | exact Away.literal (by decide)
    | apply Away.append))

private abbrev FaceAway (F : Family String) : Prop :=
  F.FaceLabelsIn (fun _ l => Away l)

private theorem faceAway_union {F G : Family String}
    (hF : FaceAway F) (hG : FaceAway G) :
    FaceAway (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

private theorem faceAway_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ e l, t e = some l → Away l) :
    FaceAway F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

/-! ## Q6E: the original refined source grammar -/

/-- The existing Q6E LO stems retain Q6SER or PROBE state-name roots.
Only these two closed literal-prefix propositions are decided. -/
theorem lo3Head_q6e_incomp (p : Bool) :
    Q6ESourceLabels.Incomp (lo3Head p).toList := by
  cases p
  · change Q6ESourceLabels.Incomp
      (chars% "c43-r1-north[north17[base,lo[e,e:kTDN.")
    decide
  · change Q6ESourceLabels.Incomp
      (chars% "c43-r1-north[north17[base,lo[o,o:kTDN.")
    decide

/-- The source theorem retains all original Q6E components, the actual
source frame and the actual inverse-rotated queried face. -/
theorem q6e_gen_no_lo3 (jf : Fin 4)
    (i : (R5Q6Lo3Q6EStructural.sourceFamily jf).Index)
    (e : Direction 3) (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    (R5Q6Lo3Q6EStructural.sourceFamily jf).gen i e ≠
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
  intro face
  exact Q6ESourceLabels.not_prefix_of_incomp (lo3Head_q6e_incomp p)
    (Q6ESourceLabels.family_stem jf i e _ face) (lo3_prefix j p f)

/-- Extract the generator of the same complete original physical tile. -/
theorem q6e_no_lo3 (jf : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Q6Lo3Q6EStructural.sourceFamily jf).stock)
    (e : Direction 3) (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    u e ≠ some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hu
  exact q6e_gen_no_lo3 jf i e j p f

/-- The original Q6E catalogue clause at the requested receiving face. -/
theorem q6e_catalogue_no_lo3 (jf : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Inventory.r5Inventory.family (.q6e jf)).stock)
    (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    u Tile.Checker.TreeStock.zm ≠
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
  change u ∈ (R5Q6Lo3Q6EStructural.sourceFamily jf).stock at hu
  exact q6e_no_lo3 jf u hu Tile.Checker.TreeStock.zm j p f

/-! ## SEED: retain the actual receiving direction -/

/-- Only the one original source face requested by the endpoint. -/
private theorem seed_tile_zm (g : Fin 6 → GluePort String) :
    FamilySeed.tile g Tile.Checker.TreeStock.zm =
      g ⟨4, by decide⟩ := by
  rfl

private theorem seed_bond_four :
    FamilySeed.bond 4 = some "SEED:zm" := by
  decide

private theorem seed_bond_five :
    FamilySeed.bond 5 = some "SEED:zp" := by
  decide

/-- The parent comparison and actual mask bit remain symbolic. -/
private theorem seed_node_zm
    (parent : Fin 6) (mask : Fin 32) (L : String)
    (h : FamilySeed.node parent mask Tile.Checker.TreeStock.zm = some L) :
    L = "SEED:zm" ∨ L = "SEED:zp" := by
  unfold FamilySeed.node at h
  rw [seed_tile_zm] at h
  by_cases hp : (⟨4, by decide⟩ : Fin 6) = parent
  · rw [if_pos hp] at h
    have hpv : parent.val = 4 :=
      congrArg (fun q : Fin 6 => q.val) hp.symm
    rw [hpv] at h
    change FamilySeed.bond 5 = some L at h
    rw [seed_bond_five] at h
    exact Or.inr (Option.some.inj h).symm
  · rw [if_neg hp] at h
    change (if Nat.testBit mask.val (if 4 < parent.val then 4 else 4 - 1)
      then FamilySeed.bond 4 else none) = some L at h
    by_cases bit : Nat.testBit mask.val (if 4 < parent.val then 4 else 4 - 1) = true
    · rw [if_pos bit, seed_bond_four] at h
      exact Or.inl (Option.some.inj h).symm
    · rw [if_neg bit] at h
      cases h

/-- At zm the source launch guard is false for an arbitrary launch string.
The genuine launch on zp and its source suffix are preserved. -/
private theorem seed_rootAtLaunch_zm
    (parent : Fin 5) (mask : Fin 16) (launch L : String)
    (h : FamilySeedV7g.rootAtLaunch parent mask launch
      Tile.Checker.TreeStock.zm = some L) :
    L = "SEED:zm" ∨ L = "SEED:zp" := by
  unfold FamilySeedV7g.rootAtLaunch at h
  rw [seed_tile_zm] at h
  change
    (if 4 = parent.val then
       FamilySeed.bond (FamilySeed.oppositeCode parent.val)
     else if Nat.testBit mask.val
         (if 4 < parent.val then 4 else 4 - 1) then
       FamilySeed.bond 4
     else none) = some L at h
  by_cases hp : 4 = parent.val
  · rw [if_pos hp, ← hp] at h
    change FamilySeed.bond 5 = some L at h
    rw [seed_bond_five] at h
    exact Or.inr (Option.some.inj h).symm
  · rw [if_neg hp] at h
    by_cases bit : Nat.testBit mask.val (if 4 < parent.val then 4 else 4 - 1) = true
    · rw [if_pos bit, seed_bond_four] at h
      exact Or.inl (Option.some.inj h).symm
    · rw [if_neg bit] at h
      cases h

/-- One original centre at the fixed face, with its actual symbolic bit. -/
private theorem seed_centre_zm
    (mask : Fin 63) (L : String)
    (h : FamilySeed.centre mask Tile.Checker.TreeStock.zm = some L) :
    L = "SEED:zm" ∨ L = "SEED:zp" := by
  unfold FamilySeed.centre at h
  rw [seed_tile_zm] at h
  split at h
  · rw [seed_bond_four] at h
    exact Or.inl (Option.some.inj h).symm
  · cases h

/-- Normalize only a label supplied by an actual source face.
The two possible seed bonds are fixed by the original normalization. -/
private theorem seed_normalized_zm
    (o : Option String) (L : String)
    (source : ∀ a : String, o = some a →
      a = "SEED:zm" ∨ a = "SEED:zp")
    (h : o.map FamilySeed.normalize = some L) :
    L = "SEED:zm" ∨ L = "SEED:zp" := by
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
  rcases source a ha with rfl | rfl
  · have hn : FamilySeed.normalize "SEED:zm" = "SEED:zm" := by
      decide
    rw [hn] at he
    exact Or.inl he.symm
  · have hn : FamilySeed.normalize "SEED:zp" = "SEED:zp" := by
      decide
    rw [hn] at he
    exact Or.inr he.symm

/-- The five original source clauses at the same queried zm face. -/
theorem seed_allows_zm
    (L : String)
    (h : R5LabelOwnershipR1Seed.allows Tile.Checker.TreeStock.zm L) :
    L = "SEED:zm" ∨ L = "SEED:zp" := by
  rcases h with
      ⟨parent, mask, h⟩ |
      ⟨parent, mask, tag, h⟩ |
      ⟨mask, h⟩ |
      ⟨i, h⟩ |
      ⟨i, h⟩
  · rw [GlueLift.liftTile_apply] at h
    exact seed_normalized_zm _ L
      (fun a ha => seed_node_zm parent mask a ha) h
  · rw [GlueLift.liftTile_apply] at h
    apply seed_normalized_zm _ L ?_ h
    intro a ha
    change FamilySeedV7g.rootAtLaunch parent mask
      (FamilySeed.rawLaunch tag) Tile.Checker.TreeStock.zm = some a at ha
    exact seed_rootAtLaunch_zm parent mask (FamilySeed.rawLaunch tag) a ha
  · rw [GlueLift.liftTile_apply] at h
    exact seed_normalized_zm _ L
      (fun a ha => seed_centre_zm mask a ha) h
  · unfold FamilySeedV7g.tdnRoot at h
    split at h
    · exact seed_rootAtLaunch_zm _ _ _ L h
    · exact seed_rootAtLaunch_zm _ _ _ L h
  · unfold FamilySeedV7g.oddRoot at h
    split at h
    · exact seed_rootAtLaunch_zm _ _ _ L h
    · exact seed_rootAtLaunch_zm _ _ _ L h

/-- Appending a physical suffix does not change the first source character. -/
private theorem seed_query_head
    (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    (FrozenFrames.label f (TdnStructuralCore.lo j p 3)).toList.head? =
      some 'c' := by
  obtain ⟨tail, prefix_eq⟩ := lo3_prefix j p f
  rw [← prefix_eq]
  cases p <;> rfl

private theorem seed_vertical_ne_lo3
    (L : String) (h : L = "SEED:zm" ∨ L = "SEED:zp")
    (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    L ≠ FrozenFrames.label f (TdnStructuralCore.lo j p 3) := by
  have hs : L.toList.head? = some 'S' := by
    rcases h with rfl | rfl <;> decide
  intro equal
  rw [equal, seed_query_head j p f] at hs
  exact (by decide : (some 'c' : Option Char) ≠ some 'S') hs

/-- The seed-family exclusion retains the same full physical tile u.
It makes no all-face assertion about the genuine TDN launch roots. -/
theorem seed_no_lo3
    (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Inventory.r5Inventory.family .seed).stock)
    (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    u Tile.Checker.TreeStock.zm ≠
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
  intro face
  obtain ⟨i, hi⟩ := Family.mem_stock.mp hu
  have grammar :
      R5LabelOwnershipR1Seed.allows Tile.Checker.TreeStock.zm
        (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
    apply R5LabelOwnershipR1Seed.installed_sound i
    rw [hi]
    exact face
  exact seed_vertical_ne_lo3 _ (seed_allows_zm _ grammar) j p f rfl

/-! ## Z10B: the original seed / DROP / six-component core union -/

namespace Z10B

private theorem probe_sep :
    ∀ s ∈ P5TOwnClass.HP5, Sep s heads := by
  lo3_sep_chars P5TOwnClass.HP5

private theorem odd_sep :
    ∀ s ∈ OwnedZ10B.oddHeads, Sep s heads := by
  lo3_sep_chars OwnedZ10B.oddHeads

private theorem leg (l : LegStructuralSource.Label) :
    Away (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;>
    dsimp only [LegStructuralSource.spell] <;> lo3_foreign_stem

private theorem root : Away Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  lo3_foreign_stem

/-- The four-part Z10B seed source is distinct from the catalogue SEED
launch-root family. Only fixed source tile faces are decomposed here. -/
private theorem seed : FaceAway Z10BStructuralSeed.family := by
  apply faceAway_of_stock
  intro t ht e l hl
  have fromLeg (r : LegStructuralSource.Role)
      (h : LegStructuralSource.tile r e = some l) : Away l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ :=
      (Z10BStructuralSeed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact fromLeg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk,
        Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
        Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk,
        Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
        Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.zm] at hl
    all_goals (subst hl; exact root)

private theorem dropPrefix (g : String) :
    Away (Q6StructuralDropSource.prefixLabel "DRP7" g) := by
  unfold Q6StructuralDropSource.prefixLabel
  split_ifs <;> lo3_foreign_stem

private theorem dropBridge (g : String) (k : Nat) :
    Away (Q6StructuralDropSource.bridgeLabel g k) := by
  dsimp only [Q6StructuralDropSource.bridgeLabel]
  lo3_foreign_stem

private theorem oldLaunch : Away (DRPString.oldLaunch false) := by
  dsimp only [DRPString.oldLaunch]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Away.literal (by decide)

private theorem portLabel : Away DRPString.portLabel := by
  dsimp only [DRPString.portLabel]
  exact Away.literal (by decide)

private theorem dropPrivate (g : String) :
    Away ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  lo3_foreign_stem

/-- The original DROP theorem keeps its preserved launch alternative and
arbitrary crossed/source labels; no writer stock is traversed. -/
private theorem dropOld : FaceAway Z10BStructuralDrop.oldFamily := by
  apply faceAway_of_stock
  intro t ht e l hl
  by_contra hn
  have hm := Family.mem_fibre.mpr ⟨ht, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ dropPrefix g))
    (fun g k hg => hn (hg ▸ dropBridge g k))
    (fun hg => hn (hg ▸ oldLaunch))] at hm
  exact Finset.notMem_empty _ hm

/-- The private writer's genuine launch is Q6SER.HEAD LO3. Its source
state-name root differs from TDN before either physical suffix. -/
private theorem dropNew : FaceAway Z10BStructuralDrop.privateFamily := by
  apply faceAway_of_stock
  intro t ht e l hl
  by_contra hn
  have hm := Family.mem_fibre.mpr ⟨ht, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel))
    (fun g hg => hn (hg ▸ dropPrivate g))] at hm
  exact Finset.notMem_empty _ hm

private theorem drop : FaceAway Z10BStructuralDrop.family :=
  faceAway_union dropOld dropNew

private theorem working (r : Q6StructuralWorkingReset.ResetRole)
    (e : Direction 3) (l : String)
    (hl : Q6StructuralWorkingReset.faces r e = some l) : Away l := by
  rcases R5StarQ6PeriodicReturnContact.wr_label_cases r e l hl with
      ⟨m, rfl⟩ | rfl | rfl
  · dsimp only [Q6StructuralWorkingReset.namespaceReset]
    lo3_foreign_stem
  · dsimp only [Q6StructuralWorkingReset.resetEntry]
    lo3_foreign_stem
  · dsimp only [Q6StructuralWorkingReset.returnEntry]
    lo3_foreign_stem

private theorem returning (p : Q6StructuralReturn.Port) :
    Away (Q6StructuralReturn.spell p) := by
  cases p <;>
    dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab] <;>
    lo3_foreign_stem

private theorem probe (l : Q6StructuralProbeReader.Label) :
    Away (Q6StructuralProbeReader.labelSpell l) :=
  Away.of_head probe_sep (P5TOwnClass.probe_headIn l)

private theorem seal_port (p : Q6StructuralSealLN.Port) :
    Away (Q6StructuralSealLN.spell p) := by
  cases p with
  | launch => exact probe (.north (.lo false .head 3))
  | _ =>
      dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
        Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]
      lo3_foreign_stem

/-- Six original source summands, preserving their queried source face.
Source states and source-role indices remain symbolic. -/
private theorem core (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralCore.coreFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : Away l := by
  rw [Z10BStructuralCore.coreFamily] at ht
  simp only [Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s, b, q, a, ha, rfl⟩ :=
      (Q6StructuralOddFamily.mem_stringFamily_stock_iff t).mp ht
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact Away.of_head odd_sep
      (OwnedG2Present.oddPresents s b q a ha e g hg)
  · obtain ⟨r, rfl, _⟩ :=
      (Q6StructuralWorkingReset.mem_fibre_iff e l t).mp
        (Family.mem_fibre.mpr ⟨ht, hl⟩)
    exact working r e l hl
  · change t ∈ Q6StructuralReturn.recipe.family.stock at ht
    rw [Q6StructuralIndex.Recipe.family_stock] at ht
    obtain ⟨r, rfl⟩ := (Q6StructuralReturn.mem_stock_iff t).mp ht
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell =
      some l at hl
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact returning p
  · obtain ⟨r, rfl⟩ := (Q6StructuralSealLN.mem_stock_iff t).mp ht
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell =
      some l at hl
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact seal_port p
  · exact Away.of_head probe_sep
      (P5TOwnClass.station_headIn t ht e l hl)
  · exact Away.of_head probe_sep
      (P5TOwnClass.reset_headIn t ht e l hl)

/-- Invert the actual physical generator and append exactly its installed
frame suffix. No equality of source and query frames is assumed. -/
private theorem installed (jf : Fin 4) :
    Free Ns (R5Inventory.r5Inventory.family (.z10b jf)) := by
  intro t ht e l hl hns
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨a, ha, rfl⟩ :=
    R5LabelOwnershipR1Z10B.installed_sound jf i e l hl
  have away : Away a := by
    rcases ha with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact seed i _ a hi
    · exact drop i _ a hi
    · exact core _ (Family.gen_mem_stock _ i) _ a hi
  exact (away.append (FrozenFrames.suffix jf)).outside hns

end Z10B

/-- The original Z10B catalogue clause at the actual receiving face. -/
theorem z10b_no_lo3 (jf : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Inventory.r5Inventory.family (.z10b jf)).stock)
    (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    u Tile.Checker.TreeStock.zm ≠
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
  intro hface
  exact Z10B.installed jf u hu Tile.Checker.TreeStock.zm _ hface
    (framed_head j p f)

/-! ## Complete original non-F constructor fold -/

/-- An internal specialization of a checked original source grammar.
Both the grammar and its separation are supplied by proofs below. -/
private theorem no_lo3_of_stemGrammar {P : List String} {F : Family String}
    (grammar : StemGrammar P F) (separate : ∀ s ∈ P, Sep s heads)
    (u : PhysicalTile 3 String) (hu : u ∈ F.stock)
    (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    u Tile.Checker.TreeStock.zm ≠
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
  intro face
  exact free_of_stemGrammar grammar separate
    u hu Tile.Checker.TreeStock.zm _ face (framed_head j p f)

/-- the source analysis's exact original non-F receiving exclusion.
All original family parameters, all twelve passes, both parities,
the arbitrary query frame and the same full tile u are retained. -/
theorem nonF_lo3_zm
    (fam : R5Inventory.Fam)
    (nonF : ∀ jf : Fin 4, fam ≠ R5Inventory.Fam.f jf)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Inventory.r5Inventory.family fam).stock)
    (j : TdnStructuralCore.Pass) (p : Bool) (f : Fin 4) :
    u Tile.Checker.TreeStock.zm ≠
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
  cases fam with
  | f jf => exact (nonF jf rfl).elim
  | q6e jf => exact q6e_catalogue_no_lo3 jf u hu j p f
  | z10b jf => exact z10b_no_lo3 jf u hu j p f
  | seed => exact seed_no_lo3 u hu j p f
  | bgate jf =>
      exact no_lo3_of_stemGrammar (bgate_grammar jf) (by decide) u hu j p f
  | bgateSide side jf =>
      exact no_lo3_of_stemGrammar (bgateSide_grammar side jf) (by decide) u hu j p f
  | cbp side =>
      exact no_lo3_of_stemGrammar (cbp_grammar side) (by decide) u hu j p f
  | cdprime jf =>
      exact no_lo3_of_stemGrammar (cdprime_grammar jf) (by decide) u hu j p f
  | drp jf =>
      exact no_lo3_of_stemGrammar (drp_grammar jf) (by decide) u hu j p f
  | fan side =>
      exact no_lo3_of_stemGrammar (fan_grammar side) (by decide) u hu j p f
  | fup side =>
      exact no_lo3_of_stemGrammar (fup_grammar side) (by decide) u hu j p f
  | leg jf =>
      exact no_lo3_of_stemGrammar (leg_grammar jf) (by decide) u hu j p f
  | originGate jf =>
      exact no_lo3_of_stemGrammar (originGate_grammar jf) (by decide) u hu j p f
  | originProbeRace jf =>
      exact no_lo3_of_stemGrammar (originProbeRace_grammar jf) (by decide) u hu j p f
  | originRetCd jf =>
      exact no_lo3_of_stemGrammar (originRetCd_grammar jf) (by decide) u hu j p f
  | originSeal jf =>
      exact no_lo3_of_stemGrammar (originSeal_grammar jf) (by decide) u hu j p f
  | q6d jf =>
      exact no_lo3_of_stemGrammar (q6d_grammar jf) (by decide) u hu j p f
  | q6eStitch jf =>
      exact no_lo3_of_stemGrammar (q6eStitch_grammar jf) (by decide) u hu j p f
  | race55 jf =>
      exact no_lo3_of_stemGrammar (race55_grammar jf) (by decide) u hu j p f
  | ret jf =>
      exact no_lo3_of_stemGrammar (ret_grammar jf) (by decide) u hu j p f
  | retSide side jf =>
      exact no_lo3_of_stemGrammar (retSide_grammar side jf) (by decide) u hu j p f

end Tile.Section4.Round3.R5StarTdnLo3NonF

#check @Tile.Section4.Round3.R5StarTdnLo3NonF.lo3_prefix
#print axioms Tile.Section4.Round3.R5StarTdnLo3NonF.lo3_prefix

#check @Tile.Section4.Round3.R5StarTdnLo3NonF.lo3Head_q6e_incomp
#print axioms Tile.Section4.Round3.R5StarTdnLo3NonF.lo3Head_q6e_incomp

#check @Tile.Section4.Round3.R5StarTdnLo3NonF.q6e_gen_no_lo3
#print axioms Tile.Section4.Round3.R5StarTdnLo3NonF.q6e_gen_no_lo3

#check @Tile.Section4.Round3.R5StarTdnLo3NonF.q6e_no_lo3
#print axioms Tile.Section4.Round3.R5StarTdnLo3NonF.q6e_no_lo3

#check @Tile.Section4.Round3.R5StarTdnLo3NonF.q6e_catalogue_no_lo3
#print axioms Tile.Section4.Round3.R5StarTdnLo3NonF.q6e_catalogue_no_lo3

#check @Tile.Section4.Round3.R5StarTdnLo3NonF.seed_allows_zm
#print axioms Tile.Section4.Round3.R5StarTdnLo3NonF.seed_allows_zm

#check @Tile.Section4.Round3.R5StarTdnLo3NonF.seed_no_lo3
#print axioms Tile.Section4.Round3.R5StarTdnLo3NonF.seed_no_lo3

#check @Tile.Section4.Round3.R5StarTdnLo3NonF.z10b_no_lo3
#print axioms Tile.Section4.Round3.R5StarTdnLo3NonF.z10b_no_lo3

#check @Tile.Section4.Round3.R5StarTdnLo3NonF.nonF_lo3_zm
#print axioms Tile.Section4.Round3.R5StarTdnLo3NonF.nonF_lo3_zm
