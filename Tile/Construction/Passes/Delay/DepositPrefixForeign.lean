/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.EdgeFree
public import Tile.Construction.Prefix.EvenSourceLabels
public import Tile.Construction.Passes.Delay.DepositRepairLabels

@[expose] public section


/-! Constructor grammar exclusions for the actual pre-P5 Q6E and Z10B
families. A fixed separating prefix survives all private, side and physical
frame suffixes. The source walk follows seed/DROP/core and the Q6E union;
it never unfolds a finite stock, path or source-state catalog. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Tile.Construction.Passes.Delay.DepositPrefixForeign
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Passes.Delay.Control

/-- The four query classes consumed by the replacement-boundary classifier.
The dormant case retains the actual source token condition. -/
def ForeignQuery (μ : Mode) (p : Parity) (g : String) : Prop :=
  (∃ k : DKey, k.live = true ∧
    g = Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) ∨
  (∃ s : DState, keyOf s = .dormant ∧
    g = Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) ∨
  (∃ k : DKey, k.live = true ∧
    g = Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) ∨
  (∃ (ph : Nat) (bit first final : Bool) (n : Nat),
    g = Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) ∨
  g = Tile.Construction.Family.F0DelayTagged.gateBase μ p

/-- Fixed query prefixes. The INVALID alternative permits a stronger grammar
lemma for every raw dormant spelling; ForeignQuery still restricts its tokens. -/
def queryHeads : List (List Char) :=
  [chars% "c43-r1-reset-start[e,D", chars% "c43-r1-reset-start[o,D",
   chars% "c43-r1-reset-start[e,I", chars% "c43-r1-reset-start[o,I",
   chars% "c43-r1-reset-tail-fork[e]#D",
   chars% "c43-r1-reset-tail-fork[o]#D", chars% "c43-r1-edge[dlyx,",
   chars% "c43-r1-north[north17[base,lo[e,e:kTRV.H",
   chars% "c43-r1-north[north17[base,lo[o,o:kTRV.H"]

/-- Prefix-incomparability is checked only on the fixed literal grammar. -/
def SepC (pc : List Char) : Prop :=
  ∀ q ∈ queryHeads, ¬ pc <+: q ∧ ¬ q <+: pc
instance sepCDecidable (pc : List Char) : Decidable (SepC pc) := by unfold SepC; infer_instance

/-- A literal prefix that separates all four query classes. -/
def PrefixHead (l : String) : Prop := ∃ pc : List Char, SepC pc ∧ pc <+: l.toList

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

/-- The one unkeyed PROBE constructor is a proper prefix of a DELAY tail
base. Its allowed side/frame suffixes will be treated explicitly. -/
def probeTail (p : Bool) : String := Tile.Construction.Prefix.ProbeResetLN.spell (.tailFork p)

/-- Complete upper grammar: a separating prefix, or exactly an unkeyed
PROBE tail. This second alternative carries no arbitrary suffix closure. -/
def Head (l : String) : Prop := PrefixHead l ∨ ∃ p : Bool, l = probeTail p

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

open Lean Elab Tactic Meta in
/-- Check a literal prefix as a character list, with no source enumeration.
The decision must normalize to true before constructing its kernel proof. -/
elab "q6foreign_head_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``PrefixHead 1 do throwError "expected PrefixHead"
  let lit := t.appArg!.consumeMData
  let .lit (.strVal s) := lit | throwError "expected literal"
  let cs := toExpr s.toList
  let prop := mkApp (mkConst ``SepC) cs
  let dec ← mkDecide prop
  let result ← withTransparency .all <| whnf (← instantiateMVars dec)
  unless result.consumeMData.isConstOf ``Bool.true do throwError "prefix does not separate"
  let h ← mkDecideProof prop
  check h
  g.assign (mkApp4 (mkConst ``head_of) lit cs (← mkEqRefl lit) h)

macro "q6foreign_prefix_tac" : tactic =>
  `(tactic| (try simp only [Bool.false_eq_true, ↓reduceIte,
               ← String.append_assoc, String.reduceAppend]
             repeat (first | q6foreign_head_lit | apply PrefixHead.append)))

macro "q6foreign_head_tac" : tactic =>
  `(tactic| (apply Head.of_prefix; q6foreign_prefix_tac))

/-- The actual side-zero marker is distinct from a DELAY key suffix. -/
theorem probeTail_side_prefix (p : Bool) : PrefixHead (probeTail p ++ "#side0") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> q6foreign_prefix_tac

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> q6foreign_prefix_tac

/-- The only source repair suffix is appended literally, rather than treated
as an arbitrary continuation of the exceptional unkeyed tail. -/
theorem Head.side {l : String} (h : Head l) : Head (l ++ "#side0") := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · exact Or.inl (probeTail_side_prefix p)

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

/-- The upper grammar of a physical family. -/
abbrev FaceHead (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ l => Head l)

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
              b)) <;> simp only [Tile.Construction.Labels.LegSource.spell] <;> q6foreign_head_tac

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  q6foreign_head_tac

/-- **Seed block.** Every face of the Z10B seed block has a separating prefix. -/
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
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_head .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_head)

/-! ## DROP block: the old (B0) and private (Q6SER) DROP7 writers -/

section Drop

open Tile.Construction.Prefix.DropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` (separated at position 7) or
`DRP7:…` (separated at position 0). -/
theorem prefix_head (g : String) : Head (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · q6foreign_head_tac
  · q6foreign_head_tac

theorem bridge_head (g : String) (k : Nat) : Head (bridgeLabel g k) := by
  simp only [bridgeLabel]
  q6foreign_head_tac

theorem oldLaunch_head : Head (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  q6foreign_head_tac

theorem portLabel_head : Head Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.portLabel]
  q6foreign_head_tac

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  q6foreign_head_tac

/-- **Old DROP7 writer.** Read off the source fibre lemma: a face label
without a separating prefix would avoid every writer spelling, so its fibre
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

/-- Q6 north LO states begin with Q6SER, including both parities. -/
theorem q6_north_head (port : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    Head (Tile.Construction.Prefix.Spelling.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase,
      Tile.Construction.Prefix.Spelling.stateSpell, Tile.Construction.Prefix.Spelling.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> q6foreign_head_tac
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
    all_goals q6foreign_head_tac

/-- The complete Q6 typed spelling grammar, before framing. -/
theorem q6_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.guidePortSpell] <;> q6foreign_head_tac
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.paritySpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> q6foreign_head_tac
  | _ => dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; q6foreign_head_tac

/-- PROBE's north LO source names begin with P, including both parities. -/
theorem probe_north_head (port : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    Head (Tile.Construction.Prefix.ProbeReader.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.PrefixeTypedProbe.probe_name_stem s
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
      Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> q6foreign_head_tac
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase]
    all_goals q6foreign_head_tac

/-- The complete PROBE typed spelling grammar. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.guidePortSpell] <;> q6foreign_head_tac
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> q6foreign_head_tac

theorem reset_namespace_head (l : String) :
    Head (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  q6foreign_head_tac

theorem reset_first_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> q6foreign_head_tac

theorem reset_final_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> q6foreign_head_tac

theorem reset_edge_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Head (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  q6foreign_head_tac

/-- Every working-reset role face has a separating prefix. -/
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
                  Tile.Construction.Prefix.Return.lab] <;> q6foreign_head_tac

theorem probe_reset_port_head (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Head (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_head (.north (.lo (!b) .head 3))
  | tailFork p => exact Or.inr ⟨p,rfl⟩
  | continueIn p =>
    cases p <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeReader.paritySpell] <;> q6foreign_head_tac
  | terminalIn p =>
    cases p <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeReader.paritySpell] <;> q6foreign_head_tac
  | edge p ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                    Tile.Construction.Prefix.ProbeResetLN.phaseStem] <;>
      q6foreign_head_tac
  | _ => dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; q6foreign_head_tac

theorem seal_port_head (a : Tile.Construction.Prefix.SealLN.Port) :
    Head (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; q6foreign_head_tac

/-- **Core.** Every face of each of the six core components has a separating
head; the PROBE repair only appends `#side0` on `yp`. -/
theorem core_head : FaceHead Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_head m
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
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        Head m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_head a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).side
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_head m

/-- **The complete Z10B source base.** -/
theorem base_head : FaceHead Tile.Construction.FrameZero.Z10BStructural.base :=
  faceHead_union seed_head (faceHead_union drop_head core_head)


/-! Q6E uses the same spelling grammar, with two even BACKWRITE overrides. -/

/-- The even spelling's two overrides retain their private Q6SER prefix. -/
theorem even_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
        Tile.Construction.Prefix.EvenStation.backwriteIn]
    q6foreign_head_tac
  case backwriteResume =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
        Tile.Construction.Prefix.EvenStation.backwriteResume]
    q6foreign_head_tac
  all_goals exact q6_label_head _

/-- Every nonblank face of a spelled typed tile has the grammar, regardless
of the tile geometry and source-state parameters. -/
theorem even_tile_head (t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.EvenStation.spellTile t e = some l) : Head l := by
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact even_label_head a

/-- BACKWRITE paths are handled by their three port constructors, without
unfolding the finite path or inspecting any geometric index. -/
theorem detour_head (i : Fin Tile.Construction.Prefix.EvenStation.detour.length)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some l) : Head l := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  beta_reduce at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals dsimp only [Tile.Construction.Prefix.EvenStation.backwriteIn,
    Tile.Construction.Prefix.EvenStation.backwriteEdge,
        Tile.Construction.Prefix.EvenStation.backwriteResume]
  all_goals q6foreign_head_tac

/-- The two spelled typed blocks and the inserted BACKWRITE path exhaust
an actual even station piece. -/
theorem even_station_piece_head (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (l : String) (h : t e = some l) : Head l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    exact even_tile_head t0 e l h
  · split_ifs at hm
    · obtain ⟨i,_,he⟩ := List.mem_map.mp hm
      cases he
      exact detour_head i e l h
    · simp at hm
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    exact even_tile_head t0 e l h

/-- The physical quotient retains a source station-piece witness. -/
theorem even_station_head : FaceHead Tile.Construction.Prefix.EvenStation.family := by
  apply faceHead_of_stock
  intro t ht e l h
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i,rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact even_station_piece_head i.1.1 i.1.2 cell.1 cell.2 hm e l h

/-- The retained even seal has only Q6SEAL, Q6SER and PROBE ports. -/
theorem even_seal_port_head (a : Tile.Construction.Prefix.SealLN.Port) :
    Head (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo true .head 3))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
      Tile.Construction.Prefix.Stitch.resetEntry, Tile.Construction.Prefix.Stitch.returnExit]
    q6foreign_head_tac

/-- The complete source Q6E union has the separating grammar. -/
theorem q6e_base_head : FaceHead Tile.Construction.Prefix.Lo3PrefixEven.sourceBase := by
  apply faceHead_union even_station_head
  apply faceHead_union
  · intro i e l h
    change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces i e).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some l at h
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact even_seal_port_head a
  · apply faceHead_union
    · intro i e l h
      exact core_head (.inr (.inr (.inr (.inr (.inl i))))) e l h
    · intro i e l h
      exact core_head (.inr (.inr (.inr (.inr (.inr i))))) e l h

/-- The physical frame changes the queried source face and appends a suffix;
both preserve a face label's separating prefix. -/
theorem framed_head (F : Tile.Construction.Family.Family String) (hF : FaceHead F) (j : Fin 4) :
    FaceHead (Tile.Construction.Frames.Frozen.family j F) := by
  intro i e l h
  change (F.gen i ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm e)).map
    (Tile.Construction.Frames.Frozen.label j) = some l at h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (hF i _ a ha).frame j

/-- A rendered query begins with one of the four query-class prefixes. -/
def QueryC (pc : List Char) : Prop := ∃ q ∈ queryHeads, q <+: pc
instance queryCDecidable (pc : List Char) : Decidable (QueryC pc) := by
    unfold QueryC; infer_instance

def QueryStem (l : String) : Prop := QueryC l.toList

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

open Lean Elab Tactic Meta in
/-- A literal prefix of a query class, checked on its character list. -/
elab "q6foreign_query_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``QueryStem 1 do throwError "expected QueryStem"
  let lit := t.appArg!.consumeMData
  let .lit (.strVal s) := lit | throwError "expected literal"
  let cs := toExpr s.toList
  let prop := mkApp (mkConst ``QueryC) cs
  let dec ← mkDecide prop
  let result ← withTransparency .all <| whnf (← instantiateMVars dec)
  unless result.consumeMData.isConstOf ``Bool.true do throwError "literal is not a query prefix"
  let h ← mkDecideProof prop
  check h
  g.assign (mkApp4 (mkConst ``query_of) lit cs (← mkEqRefl lit) h)

macro "q6foreign_query_tac" : tactic =>
  `(tactic| (try simp only [Bool.false_eq_true, ↓reduceIte,
               ← String.append_assoc, String.reduceAppend]
             repeat (first | q6foreign_query_lit | apply QueryStem.append)))

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    q6foreign_query_tac

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (chars% "c43-r1-reset-start[e,I") rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (chars% "c43-r1-reset-start[o,I") rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> q6foreign_query_tac
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> q6foreign_query_tac

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  q6foreign_query_tac

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> q6foreign_query_tac

/-- The exact physical renderer preserves the selected query prefix. -/
theorem foreign_query_rendered (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render (g,j)) := by
  have h : QueryStem g := by
    rcases hg with ⟨k,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨k,_,rfl⟩ |
      ⟨ph,bit,first,final,n,rfl⟩ | rfl
    · exact live_reset_query μ p k
    · exact dormant_reset_query μ p s
    · exact tail_query μ p k
    · exact excursion_query μ p ph bit first final n
    · exact gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

#print axioms ForeignQuery
#print axioms queryHeads
#print axioms SepC
#print axioms sepCDecidable
#print axioms PrefixHead
#print axioms PrefixHead.append
#print axioms probeTail
#print axioms Head
#print axioms Head.of_prefix
#print axioms head_of
#print axioms probeTail_side_prefix
#print axioms probeTail_frame_prefix
#print axioms Head.side
#print axioms Head.frame
#print axioms FaceHead
#print axioms faceHead_union
#print axioms faceHead_of_stock
#print axioms leg_head
#print axioms root_head
#print axioms seed_head
#print axioms prefix_head
#print axioms bridge_head
#print axioms oldLaunch_head
#print axioms portLabel_head
#print axioms private_prefix_head
#print axioms old_head
#print axioms private_head
#print axioms drop_head
#print axioms q6_north_head
#print axioms q6_label_head
#print axioms probe_north_head
#print axioms probe_label_head
#print axioms reset_namespace_head
#print axioms reset_first_head
#print axioms reset_final_head
#print axioms reset_edge_head
#print axioms reset_role_head
#print axioms return_port_head
#print axioms probe_reset_port_head
#print axioms seal_port_head
#print axioms core_head
#print axioms base_head
#print axioms even_label_head
#print axioms even_tile_head
#print axioms detour_head
#print axioms even_station_piece_head
#print axioms even_station_head
#print axioms even_seal_port_head
#print axioms q6e_base_head
#print axioms framed_head
#print axioms QueryC
#print axioms queryCDecidable
#print axioms QueryStem
#print axioms QueryStem.append
#print axioms query_of
#print axioms live_reset_query
#print axioms invalid_reset_query
#print axioms dormant_reset_query
#print axioms tail_query
#print axioms excursion_query
#print axioms gate_query
#print axioms foreign_query_rendered
#print axioms probeTail_not_query
#print axioms Head.ne_query
end Tile.Construction.Passes.Delay.DepositPrefixForeign
