/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6eTypedFamily

@[expose] public section


/-!
# The label grammar of the structural Q6E source: stems and closing characters

The catalogue entry `.q6e j` is `R5Q6Lo3Q6EStructural.sourceFamily j`, the frozen frame `j`
of the typed source union `R5Q6Lo3Q6EStructural.sourceBase` (even bit stations, retained even
seal, PROBE stations with the side-zero terminal fork, PROBE reset roles).  The census modules
that excluded a namespace from `.q6e` used to read a generated literal codebook; this module
replaces that reading by two structural facts about every face label `ℓ` of `sourceBase`:

* **stem** (`base_stemmed`): `ℓ` begins with one of the 26 literal stems `stemsC`: one per
  north17 role (the LO role split by parity and state-name root: even `Q6SER.` stations,
  `P`-rooted PROBE stations of either parity), `z9-down[z9-down[`, `c43-r1-guide-`,
  `c43-r1-edge[guide,`, `c43-r1-edge[Q6SE`, the five PROBE reset edge phases,
  `c43-r1-reset-`, `c43-r1-Q6SE`, `c43-r1-r2-port[`.  The LO split is what separates the
  source from the odd Q6SER intake port `c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]`
  and from the TDN launch `c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]`; it uses the even
  parity of the station (`Q6eTypedEven.EvenL`, carried by the generator walk);
* **closing character** (`base_closed`): `ℓ` ends in `]`, or is a label followed by the
  side-zero fork tag `#side0`.

Both are proved by one case per constructor of the four spelling grammars
(`Q6StructuralSpelling.labelSpell` through `evenSpell`, the even BACKWRITE detour,
`Q6StructuralProbeReader.labelSpell`, `Q6StructuralProbeResetLN.spell`, `sealSpell`); no stock,
station, state or tile is enumerated.  A frame only appends its suffix, so the stem survives in
every frame (`family_stem`).  A census module then separates `.q6e` from its own namespace by a
`decide` over the stems.

Stems are compared as character lists (the kernel does no UTF-8 work on them): the
tactics `stem_lit` and `closed_lit` turn a goal about a string literal into one `Eq.refl`
(literal against `String.ofList` of its characters) and one `decide` on the characters.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Tile.Section4.U4.Q6ESourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3

/-! ## 1. Stems and closing characters -/

/-- **The literal stems of the Q6E source grammar**, as character lists.  Every face label of
`sourceBase` begins with one of them (`base_stemmed`). -/
def stemsC : List (List Char) :=
  [chars% "c43-r1-north[north17[base,lo[e,e:kQ6SER.",
   chars% "c43-r1-north[north17[base,lo[e,e:kP",
   chars% "c43-r1-north[north17[base,lo[o,o:kP",
   chars% "c43-r1-north[north17[base,ln[",
   chars% "c43-r1-north[north17[base,b",
   chars% "c43-r1-north[north17[base,cp[",
   chars% "c43-r1-north[north17[base,q[",
   chars% "c43-r1-north[north17[base,d[",
   chars% "c43-r1-north[north17[base,s",
   chars% "c43-r1-north[north17[base,np[",
   chars% "c43-r1-north[north17[base,even-",
   chars% "c43-r1-north[north17[base,odd-repair[",
   chars% "c43-r1-north[north17[base,return[",
   chars% "c43-r1-north[north17[bridge,",
   chars% "z9-down[z9-down[",
   chars% "c43-r1-guide-",
   chars% "c43-r1-edge[guide,",
   chars% "c43-r1-edge[Q6SE",
   chars% "c43-r1-edge[tail,",
   chars% "c43-r1-edge[lower,",
   chars% "c43-r1-edge[west,",
   chars% "c43-r1-edge[head,",
   chars% "c43-r1-edge[bridge,",
   chars% "c43-r1-reset-",
   chars% "c43-r1-Q6SE",
   chars% "c43-r1-r2-port["]

/-- `ℓ` begins with one of the stems. -/
def Stemmed (ℓ : String) : Prop := ∃ p ∈ stemsC, p <+: ℓ.toList

/-- The character-list form of `Stemmed`, decidable. -/
def StemC (pc : List Char) : Prop := ∃ p ∈ stemsC, p <+: pc

instance (pc : List Char) : Decidable (StemC pc) := by unfold StemC; infer_instance

theorem stemmed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : StemC pc) :
    Stemmed p := by
  subst hp
  unfold Stemmed
  rw [String.toList_ofList]
  exact h

/-- `Stemmed` is stable under appending. -/
theorem Stemmed.append {ℓ : String} (h : Stemmed ℓ) (x : String) : Stemmed (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  refine ⟨p, hp, hpre.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

/-- `ℓ` ends in the closing bracket `]`. -/
def Closed (ℓ : String) : Prop := ℓ.toList.getLast? = some ']'

/-- The character-list form of `Closed`, decidable. -/
def ClosedC (pc : List Char) : Prop := pc.getLast? = some ']'

instance (pc : List Char) : Decidable (ClosedC pc) := by unfold ClosedC; infer_instance

theorem closed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : ClosedC pc) :
    Closed p := by
  subst hp
  unfold Closed
  rw [String.toList_ofList]
  exact h

/-- A closed right factor closes the concatenation. -/
theorem Closed.of_append (a : String) {b : String} (h : Closed b) : Closed (a ++ b) := by
  unfold Closed at h ⊢
  have hb : b.toList ≠ [] := by
    intro h0
    rw [h0] at h
    cases h
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]
  exact h

open Lean Elab Tactic Meta in
/-- Close `Stemmed "literal"`: the literal is `String.ofList` of its characters (`Eq.refl`), and
one stem is a prefix of those characters (`decide`); both are checked by the kernel only. -/
elab "stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Stemmed 1 do throwError "stem_lit: the goal is not `Stemmed _`"
  let lit := t.appArg!.consumeMData
  let .lit (.strVal s) := lit | throwError "stem_lit: the argument is not a string literal"
  let cs := toExpr s.toList
  let hp ← mkEqRefl lit
  let h ← mkDecideProof (mkApp (mkConst ``StemC) cs)
  g.assign (mkApp4 (mkConst ``stemmed_of) lit cs hp h)

open Lean Elab Tactic Meta in
/-- Close `Closed "literal"` in the same way. -/
elab "closed_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Closed 1 do throwError "closed_lit: the goal is not `Closed _`"
  let lit := t.appArg!.consumeMData
  let .lit (.strVal s) := lit | throwError "closed_lit: the argument is not a string literal"
  let cs := toExpr s.toList
  let hp ← mkEqRefl lit
  let h ← mkDecideProof (mkApp (mkConst ``ClosedC) cs)
  g.assign (mkApp4 (mkConst ``closed_of) lit cs hp h)

/-- A spelled label: begins with a stem and ends in `]`. -/
def Shaped (ℓ : String) : Prop := Stemmed ℓ ∧ Closed ℓ

/-- Peel a left-associated spelling down to its literal stem, and its last factor down to a
closing literal. -/
macro "shape_tac" : tactic =>
  `(tactic| (try simp only [← String.append_assoc, String.reduceAppend]
             refine ⟨?_, ?_⟩
             · repeat (first
                 | stem_lit
                 | apply Stemmed.append)
             · first
                 | closed_lit
                 | (apply Closed.of_append; closed_lit)))

/-! ## 2. The four spelling grammars -/

open Lean Elab Tactic in
/-- Succeeds exactly when the main goal mentions no local hypothesis or metavariable, so that a
following `decide` runs on closed terms only. -/
elab "closed_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasFVar || t.hasExprMVar then throwError "closed_goal: the goal is not closed"

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Q6StructuralState.State) :
    ∃ r, Q6StructuralState.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Q6StructuralState.sourceName s).toList := by
    cases s <;>
      simp only [Q6StructuralState.sourceName, ← String.append_assoc, String.reduceAppend] <;>
      repeat (first
        | (closed_goal; decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Q6StructuralState.sourceName s
        = String.ofList (Q6StructuralState.sourceName s).toList := (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

/-- **Every Q6SER typed label of the even station grammar is shaped.**  The parity hypothesis
`EvenL` is used at the LO role only, whose stem runs to the state-name root. -/
theorem labelSpell_shaped (l : Q6StructuralReader.Label) (h : Q6eTypedEven.EvenL l) :
    Shaped (Q6StructuralSpelling.labelSpell l) := by
  cases l with
  | north g =>
    cases g with
    | lo p s n =>
      replace h : p = false := h
      subst h
      obtain ⟨r, hr⟩ := q6ser_name_stem s
      dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell,
        Q6StructuralSpelling.northBase, Q6StructuralSpelling.stateSpell,
        Q6StructuralSpelling.paritySpell]
      simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
        String.reduceAppend]
      shape_tac
    | _ =>
      dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell,
          Q6StructuralSpelling.northBase]
      shape_tac
  | guide p s port =>
    cases port <;>
      (dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.guidePortSpell]
       shape_tac)
  | _ =>
    dsimp only [Q6StructuralSpelling.labelSpell]
    shape_tac

/-- The even spelling differs from `labelSpell` at the two private BACKWRITE ports only. -/
theorem evenSpell_shaped (l : Q6StructuralReader.Label) (h : Q6eTypedEven.EvenL l) :
    Shaped (Q6StructuralEvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    show Shaped "c43-r1-Q6SER[backwrite,e,in]"
    shape_tac
  case backwriteResume =>
    show Shaped "c43-r1-Q6SER[backwrite,e,resume]"
    shape_tac
  all_goals exact labelSpell_shaped _ h

theorem backwriteEdge_shaped (i : Nat) : Shaped (Q6StructuralEvenStation.backwriteEdge i) := by
  show Shaped ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  shape_tac

/-- **Every PROBE typed label is shaped** (both parities, every constructor). -/
theorem probeSpell_shaped (l : Q6StructuralProbeReader.Label) :
    Shaped (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north g =>
    cases g with
    | lo p s n =>
      obtain ⟨r, hr⟩ := Q6eTypedProbe.probe_name_stem s
      dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.northPortSpell,
        Q6StructuralProbeReader.northBase, Q6StructuralProbeReader.stateSpell,
        Q6StructuralProbeReader.paritySpell]
      cases p <;>
        (simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         shape_tac)
    | _ =>
      dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.northPortSpell,
          Q6StructuralProbeReader.northBase]
      shape_tac
  | guide p s port =>
    cases port <;>
      (dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.guidePortSpell]
       shape_tac)
  | resetStart p key =>
    dsimp only [Q6StructuralProbeReader.labelSpell]
    shape_tac

/-- **Every PROBE reset port is shaped.** -/
theorem resetSpell_shaped (p : Q6StructuralProbeResetLN.Port) :
    Shaped (Q6StructuralProbeResetLN.spell p) := by
  cases p with
  | edge p ph i =>
    cases ph <;>
      (dsimp only [Q6StructuralProbeResetLN.spell, Q6StructuralProbeResetLN.phaseStem]
       shape_tac)
  | lower p first =>
    cases first <;>
      (dsimp only [Q6StructuralProbeResetLN.spell]
       simp only [Bool.false_eq_true, ↓reduceIte]
       shape_tac)
  | launch p => exact probeSpell_shaped _
  | _ =>
    dsimp only [Q6StructuralProbeResetLN.spell]
    shape_tac

/-- **Every retained even seal port is shaped.** -/
theorem sealSpell_shaped (p : Q6StructuralSealLN.Port) :
    Shaped (R5Q6Lo3Q6EStructural.sealSpell p) := by
  cases p with
  | edge ph i =>
    show Shaped ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Q6StructuralSealLN.phaseName ph ++ "," ++ toString i ++ "]]")
    shape_tac
  | forkIn =>
    show Shaped "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
    shape_tac
  | continuePort =>
    show Shaped "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
    shape_tac
  | stopPort =>
    show Shaped "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
    shape_tac
  | originalReset =>
    show Shaped "c43-r1-reset-start[e,Q6SER-complete]"
    shape_tac
  | directReturn =>
    show Shaped "c43-r1-Q6SER-direct-return-even[to-q0]"
    shape_tac
  | launch => exact probeSpell_shaped _

/-! ## 3. The four components of the source union -/

/-- The spelled faces of an even typed tile are shaped. -/
theorem spellTile_shaped {t : PhysicalTile 3 Q6StructuralReader.Label}
    (ht : Q6eTypedEven.AllEven t) (e : Direction 3) (ℓ : String)
    (h : Q6StructuralEvenStation.spellTile t e = some ℓ) : Shaped ℓ := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_shaped l (ht e l hl)

/-- **Every face label of an even station piece is shaped.**  The station spells its typed
tiles by `evenSpell` (all of them even, by the generator walk of `Q6eTypedEven`), and the
repaired BACKWRITE detour by three direct literals. -/
theorem stationPiece_shaped (s : Q6StructuralState.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q, t) ∈ Q6StructuralEvenStation.stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : Shaped ℓ := by
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_shaped ?_ e ℓ h
    rcases List.mem_append.mp hsource with hn | hn
    · exact Q6eTypedEven.native_even s b q0 t0 hn
    · exact Q6eTypedEven.marker_even _ _ (Q6eTypedEven.mem_ite_nil hn)
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (Q6eTypedEven.mem_ite_nil hm)
    cases he
    exact Q6eTypedEven.detour_cases Shaped (evenSpell_shaped .backwriteIn trivial)
      (evenSpell_shaped .backwriteResume trivial) backwriteEdge_shaped i e ℓ h
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_shaped ?_ e ℓ h
    rcases List.mem_append.mp hsource with hg | hf
    · unfold Q6StructuralStation.patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact Q6eTypedEven.firstGuide_even s b _ (Q6eTypedEven.guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact Q6eTypedEven.fork_even s b

/-- **Every face label of the typed even station family is shaped.** -/
theorem station_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) : Shaped ℓ := by
  change t ∈ Q6StructuralEvenStation.recipe.family.stock at ht
  rw [Q6StructuralIndex.Recipe.family_stock,
    Q6StructuralIndex.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Q6StructuralEvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Q6StructuralEvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_shaped i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

/-- A face label shaped, or a shaped label followed by the side-zero fork tag. -/
def BaseShape (ℓ : String) : Prop := Shaped ℓ ∨ ∃ a, Shaped a ∧ ℓ = a ++ "#side0"

/-- **The PROBE stations with the side-zero fork repair**: shaped, possibly tagged. -/
theorem probeStation_shape (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : BaseShape ℓ := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change Z10BStructuralProbe.repair
    (Q6StructuralProbeReader.physicalSpell (Q6StructuralProbeFamily.stationFamily.gen i)) d =
      some ℓ at h
  generalize Q6StructuralProbeFamily.stationFamily.gen i = a at h
  rcases Q6eTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact Or.inl (probeSpell_shaped l)
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact Or.inr ⟨_, probeSpell_shaped l, rfl⟩

/-- **The retained PROBE reset roles are shaped.** -/
theorem reset_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Shaped ℓ := by
  obtain ⟨r, -, rfl⟩ := (Z10BStructuralProbe.mem_reset_stock t).mp ht
  change (Q6StructuralProbeResetLN.typedFaces r d).map Q6StructuralProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact resetSpell_shaped p

/-- **The retained even seal is shaped.** -/
theorem seal_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sealFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Shaped ℓ := by
  obtain ⟨r, rfl⟩ := Family.mem_stock.mp ht
  change (R5Q6Lo3Q6EStructural.sealTypedFaces r d).map R5Q6Lo3Q6EStructural.sealSpell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sealSpell_shaped p

/-- **Every face label of the source union is shaped, or shaped and tagged `#side0`.** -/
theorem base_shape (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : BaseShape ℓ := by
  rcases (Q6eTypedFamily.mem_base_stock t).mp ht with ht | ht | ht | ht
  · exact Or.inl (station_shaped t ht d ℓ h)
  · exact Or.inl (seal_shaped t ht d ℓ h)
  · exact probeStation_shape t ht d ℓ h
  · exact Or.inl (reset_shaped t ht d ℓ h)

/-- **Stem**: every face label of the source union begins with a stem. -/
theorem base_stemmed (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Stemmed ℓ := by
  rcases base_shape t ht d ℓ h with hs | ⟨a, hs, rfl⟩
  · exact hs.1
  · exact hs.1.append _

/-- **Closing character**: every face label of the source union ends in `]`, or is a label
followed by `#side0`. -/
theorem base_closed (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Closed ℓ ∨ ∃ a, ℓ = a ++ "#side0" := by
  rcases base_shape t ht d ℓ h with hs | ⟨a, -, rfl⟩
  · exact Or.inl hs.2
  · exact Or.inr ⟨a, rfl⟩

/-! ## 4. Every frame -/

/-- A generated face of frame `j` is the frame label of a face of a source-union tile. -/
theorem family_face (j : Fin 4) (i : (R5Q6Lo3Q6EStructural.sourceFamily j).Index)
    (e : Direction 3) (l : String) (h : (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e = some l) :
    ∃ t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock, ∃ d : Direction 3, ∃ ℓ : String,
      t d = some ℓ ∧ l = FrozenFrames.label j ℓ := by
  change FrozenFrames.tile j (R5Q6Lo3Q6EStructural.sourceBase.gen i) e = some l at h
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, Family.gen_mem_stock R5Q6Lo3Q6EStructural.sourceBase i, _, ℓ, hℓ, rfl⟩

/-- **Every face label of `sourceFamily j` is a stem followed by a string.** -/
theorem family_stem (j : Fin 4) (i : (R5Q6Lo3Q6EStructural.sourceFamily j).Index)
    (e : Direction 3) (l : String) (h : (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e = some l) :
    ∃ p ∈ stemsC, ∃ rest : String, l = String.ofList p ++ rest := by
  obtain ⟨t, ht, d, ℓ, hℓ, rfl⟩ := family_face j i e l h
  obtain ⟨p, hp, r, hr⟩ := (base_stemmed t ht d ℓ hℓ).append (FrozenFrames.suffix j)
  refine ⟨p, hp, String.ofList r, ?_⟩
  apply String.toList_injective
  rw [String.toList_append, String.toList_ofList, String.toList_ofList, hr]
  rfl

/-- A string with prefix `q` cannot also have a stem prefix, when `q` is prefix-incomparable
with every stem. -/
def Incomp (q : List Char) : Prop := ∀ p ∈ stemsC, ¬ p <+: q ∧ ¬ q <+: p

instance (q : List Char) : Decidable (Incomp q) := by unfold Incomp; infer_instance

theorem not_prefix_of_incomp {q : List Char} (hq : Incomp q) {l : String}
    (hl : ∃ p ∈ stemsC, ∃ rest : String, l = String.ofList p ++ rest) : ¬ q <+: l.toList := by
  obtain ⟨p, hp, rest, rfl⟩ := hl
  intro hpre
  rw [String.toList_append, String.toList_ofList] at hpre
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append p rest.toList) with h | h
  · exact (hq p hp).2 h
  · exact (hq p hp).1 h

end Tile.Section4.U4.Q6ESourceLabels

#print axioms Tile.Section4.U4.Q6ESourceLabels.base_shape
#print axioms Tile.Section4.U4.Q6ESourceLabels.base_closed
#print axioms Tile.Section4.U4.Q6ESourceLabels.family_stem
#print axioms Tile.Section4.U4.Q6ESourceLabels.not_prefix_of_incomp
