/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Anchored
import Tile.ATAM.Transitivity

/-!
# Compatible-prefix replay and persistent conflicts

Plan §7.3 ("Compatible-prefix replay", "Conflict / compatibility") and §7.10 row
`ATAM/Paths/Compatible`.

A typed word projects to a partial assembly `TypedWord.asm` (first occurrence wins; on a
position-simple word every node is read back exactly).  Compatibility of a word with a
configuration is the **core** relation `Configuration.Compatible α (asm w)`; the pointwise
form `TypedWord.CompatibleWith` and the conflict predicate `TypedWord.Conflict` (a common
position carrying a *different* tile type, not mere geometric intersection) are adapters.

* **PATH3** (`compatiblePrefix_replay`).  Scan a nonempty simple positive inventory word
  `E` against a legal state `α` from an occupied parent bonded to `E₀`: agreeing occupied
  nodes are accepted (skipped), vacant nodes are placed, and the scan stops before the first
  occupied disagreement.  The three outputs are kept apart: the recorded prefix
  `F = compatiblePrefix α E`, the fresh-placement sublist `J = freshPlacements α E` (which
  omits the agreement nodes) and the legal union `β = α ∪ asm F`, reached from `α` by an
  exact `PlacementRun` whose placement list is `J`.  If `F ≠ E`, the next node of `E` is
  occupied in `α` by a different tile type.  Produced `α` gives produced `β`.
* **PATH5** (`conflict_mono`).  A conflict of a simple typed path with `α` persists in every
  extension `β ⊇ α`; then `asm P ⊄ β` and `β` is not compatible with `asm P`.  In particular
  it persists along finite or omega production (`conflict_mono_of_produces`).

## Exported declarations (plan §7.10 row `ATAM/Paths/Compatible`)

* `Tile.ATAM.Paths.TypedWord.asm` (+ `asm_nil`, `asm_cons`, `asm_eq_none_iff`,
  `asm_of_mem`, `mem_of_asm_eq_some`) — the partial assembly of a word [PATH3, PATH5].
* `Tile.ATAM.Paths.TypedWord.AgreesWith`, `Tile.ATAM.Paths.TypedWord.CompatibleWith`,
  `Tile.ATAM.Paths.TypedWord.Conflict` — pointwise agreement and conflict [PATH5].
* `Tile.ATAM.Paths.TypedWord.compatible_iff_compatibleWith`,
  `Tile.ATAM.Paths.TypedWord.conflict_iff_not_compatible` — adapters to the core
  `Configuration.Compatible` [PATH5].
* `Tile.ATAM.Paths.compatiblePrefix`, `Tile.ATAM.Paths.freshPlacements` — the recorded
  prefix `F` and the fresh placements `J` [PATH3].
* `Tile.ATAM.Paths.compatiblePrefix_prefix`, `Tile.ATAM.Paths.compatiblePrefix_agrees`,
  `Tile.ATAM.Paths.compatiblePrefix_next_conflict`, `Tile.ATAM.Paths.compatiblePrefix_eq_self`,
  `Tile.ATAM.Paths.freshPlacements_eq_nil` — scan facts [PATH3];
  `Tile.ATAM.Paths.takeWhile_true_of_mem`, `Tile.ATAM.Paths.takeWhile_eq_self_of_forall`,
  `Tile.ATAM.Paths.takeWhile_next_false` — list helpers.
* `Tile.ATAM.Paths.scanReplay` — the replay induction behind PATH3.
* `Tile.ATAM.Paths.compatiblePrefix_replay` — PATH3.
* `Tile.ATAM.Paths.conflict_mono`, `Tile.ATAM.Paths.conflict_mono_of_produces` — PATH5.
* Non-vacuity examples in `Tile.ATAM.Paths.Example` (PATH3 on the line system of
  `Tile/ATAM/Paths/Anchored.lean`, with full skipping when replayed over its own output;
  PATH5 on a two-type configuration; PATH3's early-stop branch `F ≠ E` on the two-type line
  system `twoTypeSystem`, replaying `mixedPath` against a produced state).
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord

/-- The partial assembly of a word: the first node at a position wins.  On a
position-simple word every node is read back exactly (`asm_of_mem`). -/
def asm (w : TypedWord d PortState) : Configuration (Position d) (TileType d PortState) :=
  w.foldr (fun n c => Configuration.place c n.1 n.2) Configuration.empty

@[simp] theorem asm_nil : asm ([] : TypedWord d PortState) = Configuration.empty := rfl

theorem asm_cons (n : Node d PortState) (w : TypedWord d PortState) :
    asm (n :: w) = Configuration.place (asm w) n.1 n.2 := rfl

/-- A position is vacant in `asm w` iff it is not a position of `w`. -/
theorem asm_eq_none_iff (w : TypedWord d PortState) (p : Position d) :
    asm w p = none ↔ p ∉ positions w := by
  induction w with
  | nil => simp
  | cons n w ih =>
      rw [asm_cons, positions_cons, List.mem_cons]
      by_cases hp : p = n.1
      · subst hp
        simp
      · rw [Configuration.place_of_ne _ _ hp, ih]
        simp [hp]

/-- A value of `asm w` is a node of `w`. -/
theorem mem_of_asm_eq_some {w : TypedWord d PortState} {p : Position d}
    {t : TileType d PortState} (h : asm w p = some t) : (p, t) ∈ w := by
  induction w with
  | nil => simp at h
  | cons n w ih =>
      rw [asm_cons] at h
      by_cases hp : p = n.1
      · subst hp
        rw [Configuration.place_same] at h
        cases h
        exact List.mem_cons_self
      · rw [Configuration.place_of_ne _ _ hp] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- On a position-simple word every node is read back exactly. -/
theorem asm_of_mem {w : TypedWord d PortState} (hnd : (positions w).Nodup)
    {n : Node d PortState} (hn : n ∈ w) : asm w n.1 = some n.2 := by
  induction w with
  | nil => simp at hn
  | cons m w ih =>
      rw [positions_cons, List.nodup_cons] at hnd
      rw [asm_cons]
      rcases List.mem_cons.mp hn with rfl | hn
      · exact Configuration.place_same _ _ _
      · have hne : n.1 ≠ m.1 := by
          intro heq
          exact hnd.1 (heq ▸ mem_positions.mpr ⟨n, hn, rfl⟩)
        rw [Configuration.place_of_ne _ _ hne]
        exact ih hnd.2 hn

/-- A node agrees with a configuration: the configuration is vacant at its position or
carries exactly its tile type there. -/
def AgreesWith (α : Configuration (Position d) (TileType d PortState))
    (n : Node d PortState) : Prop :=
  ∀ t, α n.1 = some t → t = n.2

/-- Pointwise compatibility of a word with a configuration. -/
def CompatibleWith (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : Prop :=
  ∀ n ∈ w, AgreesWith α n

/-- A conflict: some node of the word sits at a position occupied in `α` by a different
tile type.  This is typed disagreement, not geometric intersection. -/
def Conflict (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : Prop :=
  ∃ n ∈ w, ∃ t, α n.1 = some t ∧ t ≠ n.2

/-- Adapter to the core relation: for a position-simple word, `Compatible α (asm w)` is
pointwise agreement. -/
theorem compatible_iff_compatibleWith {w : TypedWord d PortState}
    (hnd : (positions w).Nodup) (α : Configuration (Position d) (TileType d PortState)) :
    Configuration.Compatible α (asm w) ↔ CompatibleWith α w := by
  constructor
  · intro h n hn t ht
    exact h n.1 t n.2 ht (asm_of_mem hnd hn)
  · intro h p x y hx hy
    exact h (p, y) (mem_of_asm_eq_some hy) x hx

/-- For a position-simple word, a conflict is exactly incompatibility in the core
sense. -/
theorem conflict_iff_not_compatible {w : TypedWord d PortState}
    (hnd : (positions w).Nodup) (α : Configuration (Position d) (TileType d PortState)) :
    Conflict α w ↔ ¬ Configuration.Compatible α (asm w) := by
  rw [compatible_iff_compatibleWith hnd]
  constructor
  · rintro ⟨n, hn, t, ht, hne⟩ hc
    exact hne (hc n hn t ht)
  · intro h
    by_contra hno
    apply h
    intro n hn t ht
    by_contra hne
    exact hno ⟨n, hn, t, ht, hne⟩

end TypedWord

open TypedWord

/-! ## PATH3: the scan -/

open Classical in
/-- The recorded prefix `F` of the compatible-prefix scan: the longest prefix of `w` all of
whose nodes agree with `α` (vacant, or occupied by the same type).  The scan stops before
the first occupied disagreement. -/
noncomputable def compatiblePrefix (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : TypedWord d PortState :=
  w.takeWhile fun n => decide (AgreesWith α n)

/-- The fresh placements `J`: the nodes of the recorded prefix that are vacant in `α`, in
order.  `J` omits the agreement nodes, which stay part of `F`. -/
noncomputable def freshPlacements (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : TypedWord d PortState :=
  (compatiblePrefix α w).filter fun n => (α n.1).isNone

theorem compatiblePrefix_prefix (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : compatiblePrefix α w <+: w :=
  List.takeWhile_prefix _

theorem takeWhile_true_of_mem (p : Node d PortState → Bool) :
    ∀ (w : TypedWord d PortState) {n : Node d PortState}, n ∈ w.takeWhile p → p n = true
  | [], _, hn => by simp at hn
  | a :: w, n, hn => by
      by_cases ha : p a = true
      · rw [List.takeWhile_cons_of_pos ha, List.mem_cons] at hn
        rcases hn with rfl | hn
        · exact ha
        · exact takeWhile_true_of_mem p w hn
      · rw [List.takeWhile_cons_of_neg ha] at hn
        simp at hn

theorem takeWhile_eq_self_of_forall (p : Node d PortState → Bool) :
    ∀ (w : TypedWord d PortState), (∀ n ∈ w, p n = true) → w.takeWhile p = w
  | [], _ => rfl
  | a :: w, h => by
      rw [List.takeWhile_cons_of_pos (h a List.mem_cons_self),
        takeWhile_eq_self_of_forall p w (fun n hn => h n (List.mem_cons_of_mem _ hn))]

theorem compatiblePrefix_agrees (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : CompatibleWith α (compatiblePrefix α w) := by
  intro n hn
  unfold compatiblePrefix at hn
  simpa using takeWhile_true_of_mem _ w hn

theorem takeWhile_next_false (p : Node d PortState → Bool) :
    ∀ (w : TypedWord d PortState) (h : (w.takeWhile p).length < w.length),
      p (w[(w.takeWhile p).length]) = false
  | [], h => absurd h (by simp)
  | a :: w, h => by
      by_cases ha : p a = true
      · have hlen : ((a :: w).takeWhile p).length = (w.takeWhile p).length + 1 := by
          simp [ha]
        have h' : (w.takeWhile p).length < w.length := by
          simp only [hlen, List.length_cons] at h
          omega
        have := takeWhile_next_false p w h'
        simp only [List.getElem_cons_succ, hlen]
        exact this
      · have hlen : ((a :: w).takeWhile p).length = 0 := by
          simp [ha]
        simp only [hlen, List.getElem_cons_zero]
        simpa using ha

/-- If the scan stops early, the next node of `w` is occupied in `α` by a different tile
type. -/
theorem compatiblePrefix_next_conflict
    (α : Configuration (Position d) (TileType d PortState)) (w : TypedWord d PortState)
    (h : (compatiblePrefix α w).length < w.length) :
    ∃ t, α (w[(compatiblePrefix α w).length]).1 = some t ∧
      t ≠ (w[(compatiblePrefix α w).length]).2 := by
  unfold compatiblePrefix at h ⊢
  have hf := @of_decide_eq_false _ (Classical.propDecidable _) (takeWhile_next_false _ w h)
  simp only [AgreesWith, not_forall] at hf
  rcases hf with ⟨t, ht, hne⟩
  exact ⟨t, ht, hne⟩

/-! ## PATH3: replay -/

variable {Label : Type*} [DecidableEq Label]

/-- The replay induction of PATH3.  Every node of `tail` agrees with `current`, and
`current` coincides with a fixed reference `α0` on the positions of `tail`.  Placing exactly
the nodes vacant in `α0` (in order) is an exact `PlacementRun` from `current`, after which
every node of `tail` is present and nothing else changed. -/
theorem scanReplay (S : System d Label) (htemperature : S.TemperatureOne)
    (α0 : RawAssembly d (GluePort Label)) :
    ∀ (tail : TypedWord d (GluePort Label)) (current : S.State)
      (parent : Node d (GluePort Label)),
      current.1 parent.1 = some parent.2 →
      (parent :: tail).IsChain (PositiveRouteStep S.glue.interactionLaw) →
      (positions tail).Nodup →
      (∀ n ∈ tail, n.2 ∈ S.tileSet) →
      CompatibleWith current.1 tail →
      (∀ n ∈ tail, current.1 n.1 = α0 n.1) →
      ∃ finish : S.State,
        S.PlacementRun current
            ((tail.filter fun n => (α0 n.1).isNone).map (System.placementOfNode S)) finish ∧
          (∀ n ∈ tail, finish.1 n.1 = some n.2) ∧
            ∀ p, p ∉ positions tail → finish.1 p = current.1 p
  | [], current, _, _, _, _, _, _, _ =>
      ⟨current, by simpa using System.PlacementRun.nil current, by simp, fun _ _ => rfl⟩
  | child :: rest, current, parent, hparent, hchain, hnodup, hinv, hagree, hcur => by
      rw [List.isChain_cons_cons] at hchain
      rw [positions_cons, List.nodup_cons] at hnodup
      have hrestne : ∀ n ∈ rest, n.1 ≠ child.1 := by
        intro n hn heq
        exact hnodup.1 (heq ▸ mem_positions.mpr ⟨n, hn, rfl⟩)
      have hrestinv : ∀ n ∈ rest, n.2 ∈ S.tileSet :=
        fun n hn => hinv n (List.mem_cons_of_mem _ hn)
      cases hα0 : α0 child.1 with
      | none =>
          have hvac : Configuration.Vacant current.1 child.1 := by
            unfold Configuration.Vacant
            rw [hcur child List.mem_cons_self, hα0]
          have hattach : S.CanAttach current child.1 child.2 :=
            System.CanAttach.of_positiveRouteStep S htemperature current hparent
              (hinv child List.mem_cons_self) hvac hchain.1
          let next := S.attachState current child.1 child.2 hattach
          have hnext : ∀ p, p ≠ child.1 → next.1 p = current.1 p := by
            intro p hp
            change (S.attachState current child.1 child.2 hattach).1 p = _
            rw [S.attachState_val]
            exact Configuration.place_of_ne _ _ hp
          have hnextchild : next.1 child.1 = some child.2 := by
            change (S.attachState current child.1 child.2 hattach).1 _ = _
            rw [S.attachState_val]
            exact Configuration.place_same _ _ _
          rcases scanReplay S htemperature α0 rest next child hnextchild hchain.2 hnodup.2
              hrestinv
              (fun n hn t ht => hagree n (List.mem_cons_of_mem _ hn) t
                (by rw [← hnext n.1 (hrestne n hn)]; exact ht))
              (fun n hn => by
                rw [hnext n.1 (hrestne n hn)]
                exact hcur n (List.mem_cons_of_mem _ hn)) with
            ⟨finish, hrun, hplaced, hoff⟩
          refine ⟨finish, ?_, ?_, ?_⟩
          · have hf : ((child :: rest).filter fun n => (α0 n.1).isNone) =
                child :: rest.filter fun n => (α0 n.1).isNone := by
              simp [hα0]
            rw [hf, List.map_cons]
            exact System.PlacementRun.cons hattach hrun
          · intro n hn
            rcases List.mem_cons.mp hn with rfl | hn
            · exact (hrun.toFiniteProduces S).isSubconfiguration S _ _ hnextchild
            · exact hplaced n hn
          · intro p hp
            rw [positions_cons, List.mem_cons, not_or] at hp
            rw [hoff p hp.2, hnext p hp.1]
      | some t =>
          have hcurchild : current.1 child.1 = some child.2 := by
            have ht : current.1 child.1 = some t := by
              rw [hcur child List.mem_cons_self, hα0]
            rw [← hagree child List.mem_cons_self t ht]
            exact ht
          rcases scanReplay S htemperature α0 rest current child hcurchild hchain.2 hnodup.2
              hrestinv (fun n hn => hagree n (List.mem_cons_of_mem _ hn))
              (fun n hn => hcur n (List.mem_cons_of_mem _ hn)) with
            ⟨finish, hrun, hplaced, hoff⟩
          refine ⟨finish, ?_, ?_, ?_⟩
          · have hf : ((child :: rest).filter fun n => (α0 n.1).isNone) =
                rest.filter fun n => (α0 n.1).isNone := by
              simp [hα0]
            rw [hf]
            exact hrun
          · intro n hn
            rcases List.mem_cons.mp hn with rfl | hn
            · rw [hoff n.1 hnodup.1]
              exact hcurchild
            · exact hplaced n hn
          · intro p hp
            rw [positions_cons, List.mem_cons, not_or] at hp
            exact hoff p hp.2

/-- **PATH3 (compatible-prefix replay).**  At temperature one, let `α` be a legal state,
`E` a typed path (nonempty, position-simple, positive) with inventory tiles, and `parent` a
node occupied in `α` with a positive bond to `E₀`.  Let `F = compatiblePrefix α E` (the
recorded prefix) and `J = freshPlacements α E` (its nodes vacant in `α`).  Then

1. `F` is a prefix of `E`, every node of `F` agrees with `α`, and the nodes of `F` not in
   `J` are exactly occupied in `α` with their own type;
2. there is a legal `β` with an exact `PlacementRun α J β` (so `α` finitely produces `β`);
3. `β = α ∪ asm F` as the core compatible join, and every node of `F` occurs in `β`;
4. if `F ≠ E` (i.e. `|F| < |E|`), the next node `E[|F|]` sits at a position occupied in
   `α` by a different tile type;
5. whatever produces `α` (finitely or by an omega sequence) also produces `β`. -/
theorem compatiblePrefix_replay (S : System d Label) (htemperature : S.TemperatureOne)
    (α : S.State) (parent : Node d (GluePort Label))
    (E : TypedPath d S.glue.interactionLaw)
    (hparent : α.1 parent.1 = some parent.2)
    (hstep : PositiveRouteStep S.glue.interactionLaw parent E.head)
    (hinv : ∀ n ∈ E.nodes, n.2 ∈ S.tileSet) :
    compatiblePrefix α.1 E.nodes <+: E.nodes ∧
      CompatibleWith α.1 (compatiblePrefix α.1 E.nodes) ∧
      (∀ n ∈ compatiblePrefix α.1 E.nodes, n ∉ freshPlacements α.1 E.nodes →
          α.1 n.1 = some n.2) ∧
      (∀ n ∈ freshPlacements α.1 E.nodes, Configuration.Vacant α.1 n.1) ∧
      ∃ β : S.State,
        S.PlacementRun α ((freshPlacements α.1 E.nodes).map (System.placementOfNode S)) β ∧
          S.FiniteProduces α β ∧
          (∃ hc : Configuration.Compatible α.1 (asm (compatiblePrefix α.1 E.nodes)),
            β.1 = Configuration.join α.1 (asm (compatiblePrefix α.1 E.nodes)) hc) ∧
          (∀ n ∈ compatiblePrefix α.1 E.nodes, β.1 n.1 = some n.2) ∧
          (∀ h : (compatiblePrefix α.1 E.nodes).length < E.nodes.length,
            ∃ t, α.1 (E.nodes[(compatiblePrefix α.1 E.nodes).length]).1 = some t ∧
              t ≠ (E.nodes[(compatiblePrefix α.1 E.nodes).length]).2) ∧
          ∀ γ : S.State, S.Produces γ α → S.Produces γ β := by
  set F := compatiblePrefix α.1 E.nodes with hFdef
  have hpre : F <+: E.nodes := compatiblePrefix_prefix _ _
  have hagree : CompatibleWith α.1 F := compatiblePrefix_agrees _ _
  have htake : F = E.nodes.take F.length := List.prefix_iff_eq_take.mp hpre
  have hsimpleF : SimplePositive S.glue.interactionLaw F := by
    rw [htake]
    exact E.simple.take _
  have hchainE : (parent :: E.nodes).IsChain (PositiveRouteStep S.glue.interactionLaw) := by
    rw [List.isChain_cons]
    refine ⟨?_, E.chain⟩
    intro y hy
    rw [List.head?_eq_head E.ne_nil, Option.mem_some_iff] at hy
    subst y
    exact hstep
  have hchainF : (parent :: F).IsChain (PositiveRouteStep S.glue.interactionLaw) := by
    have : parent :: F = (parent :: E.nodes).take (F.length + 1) := by
      rw [List.take_succ_cons, ← htake]
    rw [this]
    exact hchainE.take _
  have hinvF : ∀ n ∈ F, n.2 ∈ S.tileSet := fun n hn => hinv n (hpre.subset hn)
  rcases scanReplay S htemperature α.1 F α parent hparent hchainF hsimpleF.1 hinvF hagree
      (fun _ _ => rfl) with ⟨β, hrun, hplaced, hoff⟩
  have hcompat : Configuration.Compatible α.1 (asm F) :=
    (compatible_iff_compatibleWith hsimpleF.1 α.1).mpr hagree
  refine ⟨hpre, hagree, ?_, ?_, β, hrun, hrun.toFiniteProduces S, ⟨hcompat, ?_⟩, hplaced,
    compatiblePrefix_next_conflict α.1 E.nodes, ?_⟩
  · intro n hn hnJ
    have hnot : (α.1 n.1).isNone = false := by
      by_contra hc
      exact hnJ (List.mem_filter.mpr ⟨hn, by simpa using hc⟩)
    cases hαn : α.1 n.1 with
    | none => simp [hαn] at hnot
    | some t => rw [← hagree n hn t hαn]
  · intro n hn
    have := (List.mem_filter.mp hn).2
    unfold Configuration.Vacant
    simpa using this
  · funext p
    by_cases hp : p ∈ positions F
    · rcases mem_positions.mp hp with ⟨n, hn, rfl⟩
      rw [hplaced n hn]
      unfold Configuration.join
      cases hαn : α.1 n.1 with
      | none => simp [asm_of_mem hsimpleF.1 hn]
      | some t => simp [hagree n hn t hαn]
    · rw [hoff p hp]
      unfold Configuration.join
      cases hαp : α.1 p with
      | none => simp [(asm_eq_none_iff F p).mpr hp]
      | some t => rfl
  · intro γ hγ
    exact System.Produces.trans S hγ (System.FiniteProduces.toProduces S
      (hrun.toFiniteProduces S))

/-! ## PATH5: persistent conflict -/

/-- **PATH5.** Let `P` be a typed path (position-simple) and `α ⊆ β` configurations.  If
`α` conflicts with `P` (a common position carrying a different type), then so does `β`;
consequently `β` is not compatible with `asm P` in the core sense and `asm P ⊄ β`. -/
theorem conflict_mono {law : Model.InteractionLaw PortState} (P : TypedPath d law)
    {α β : Configuration (Position d) (TileType d PortState)}
    (hsub : Configuration.IsSubconfiguration α β) (hc : Conflict α P.nodes) :
    Conflict β P.nodes ∧ ¬ Configuration.Compatible β (asm P.nodes) ∧
      ¬ Configuration.IsSubconfiguration (asm P.nodes) β := by
  rcases hc with ⟨n, hn, t, ht, hne⟩
  have hβ : Conflict β P.nodes := ⟨n, hn, t, hsub _ _ ht, hne⟩
  refine ⟨hβ, (conflict_iff_not_compatible P.nodup β).mp hβ, ?_⟩
  intro hle
  have h1 : β n.1 = some n.2 := hle _ _ (asm_of_mem P.nodup hn)
  exact hne (Configuration.value_unique (hsub _ _ ht) h1)

/-- **PATH5 (production form).** A conflict with a legal state persists in every state it
finitely or omega produces. -/
theorem conflict_mono_of_produces (S : System d Label) {α γ : S.State}
    (hprod : S.Produces α γ) (P : TypedPath d S.glue.interactionLaw)
    (hc : Conflict α.1 P.nodes) :
    Conflict γ.1 P.nodes ∧ ¬ Configuration.Compatible γ.1 (asm P.nodes) ∧
      ¬ Configuration.IsSubconfiguration (asm P.nodes) γ.1 :=
  conflict_mono P (System.Produces.isSubconfiguration S hprod) hc

/-- If every node agrees with `α`, the scan records the whole word. -/
theorem compatiblePrefix_eq_self {α : Configuration (Position d) (TileType d PortState)}
    {w : TypedWord d PortState} (h : CompatibleWith α w) : compatiblePrefix α w = w := by
  unfold compatiblePrefix
  apply takeWhile_eq_self_of_forall
  intro n hn
  simpa using h n hn

/-- If every node is already present in `α` with its own type, nothing is placed. -/
theorem freshPlacements_eq_nil {α : Configuration (Position d) (TileType d PortState)}
    {w : TypedWord d PortState} (h : ∀ n ∈ w, α n.1 = some n.2) :
    freshPlacements α w = [] := by
  unfold freshPlacements
  rw [List.filter_eq_nil_iff]
  intro n hn
  simp [h n ((compatiblePrefix_prefix α w).subset hn)]

/-! ## Non-vacuity -/

namespace Example

/-- PATH3 on the line system of `Tile/ATAM/Paths/Anchored.lean`.  From the seed the anchored
path `1, 2` is recorded in full; replaying it over the resulting producible state `β` skips
every node (`F = E`, `J = []`) and the replay ends with all of `E` present. -/
example : ∃ β : lineSystem.State, lineSystem.Producible β ∧
    compatiblePrefix lineSystem.seedState.1 twoPath.nodes = twoPath.nodes ∧
    compatiblePrefix β.1 twoPath.nodes = twoPath.nodes ∧
      freshPlacements β.1 twoPath.nodes = [] ∧
        ∃ γ : lineSystem.State,
          lineSystem.PlacementRun β
            ((freshPlacements β.1 twoPath.nodes).map (System.placementOfNode lineSystem)) γ ∧
            ∀ n ∈ twoPath.nodes, γ.1 n.1 = some n.2 := by
  have hseedF : compatiblePrefix lineSystem.seedState.1 twoPath.nodes = twoPath.nodes := by
    apply compatiblePrefix_eq_self
    intro n hn t ht
    rw [twoPath_anchored.vacant n hn] at ht
    cases ht
  rcases compatiblePrefix_replay lineSystem lineSystem_temperatureOne lineSystem.seedState
      seedNode twoPath seedNode_occupied twoPath_anchored.parent_step
      twoPath_anchored.inventory with
    ⟨_, _, _, _, β, _, hfin, _, hplaced, _, _⟩
  rw [hseedF] at hplaced
  have hsub := hfin.isSubconfiguration lineSystem
  rcases compatiblePrefix_replay lineSystem lineSystem_temperatureOne β seedNode twoPath
      (hsub _ _ seedNode_occupied) twoPath_anchored.parent_step
      twoPath_anchored.inventory with
    ⟨_, _, _, _, γ, hrun, _, _, hplacedγ, _, _⟩
  have hβF : compatiblePrefix β.1 twoPath.nodes = twoPath.nodes := by
    apply compatiblePrefix_eq_self
    intro n hn t ht
    rw [hplaced n hn] at ht
    exact (Option.some.inj ht).symm
  rw [hβF] at hplacedγ
  exact ⟨β, Or.inl hfin, hseedF, hβF, freshPlacements_eq_nil hplaced, γ, hrun, hplacedγ⟩

/-- A two-valued port law for the PATH5 example. -/
def boolLaw : Model.InteractionLaw Bool := ⟨fun _ _ => 1, fun _ _ => rfl⟩

/-- Two distinct tile types over `Bool` ports. -/
def tileA : TileType 1 Bool := fun _ => true

/-- Two distinct tile types over `Bool` ports. -/
def tileB : TileType 1 Bool := fun _ => false

theorem tileA_ne_tileB : tileA ≠ tileB := by
  intro h
  have := congrFun h ⟨0, AxisSign.positive⟩
  simp [tileA, tileB] at this

/-- PATH5: the configuration with `tileA` at `0` conflicts with the one-node path
`(0, tileB)`, and so does every extension of it. -/
example : ∀ β : Configuration (Position 1) (TileType 1 Bool),
    Configuration.IsSubconfiguration (Configuration.place Configuration.empty (pt 0) tileA) β →
      Conflict β (TypedPath.single (law := boolLaw) (pt 0, tileB)).nodes ∧
        ¬ Configuration.Compatible β
          (asm (TypedPath.single (law := boolLaw) (pt 0, tileB)).nodes) := by
  intro β hsub
  have hc : Conflict (Configuration.place Configuration.empty (pt 0) tileA)
      (TypedPath.single (law := boolLaw) (pt 0, tileB)).nodes :=
    ⟨(pt 0, tileB), by simp, tileA, Configuration.place_same _ _ _, tileA_ne_tileB⟩
  exact ⟨(conflict_mono _ hsub hc).1, (conflict_mono _ hsub hc).2.1⟩

/-! ### PATH3 early stop: a two-type line system -/

/-- The half-glued tile: only its negative face carries the glue `()`. -/
def halfTile : TileType 1 (GluePort Unit) :=
  fun e => if e.sign = AxisSign.negative then some () else none

theorem lineTile_ne_halfTile : lineTile ≠ halfTile := by
  intro h
  have := congrFun h ⟨0, AxisSign.positive⟩
  simp [lineTile, halfTile] at this

/-- The line system with a second tile type `halfTile` in its inventory (same glue, same
singleton seed `(0, lineTile)`, temperature one). -/
def twoTypeSystem : System 1 Unit where
  glue := lineSystem.glue
  tileSet := {lineTile, halfTile}
  seed := lineSystem.seed
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := lineSystem.seed_finite
  seed_isAssembly := lineSystem.seed_isAssembly
  seed_usesOnly := by
    intro p c hc
    have := lineSystem.seed_usesOnly p c hc
    simp only [lineSystem, Finset.mem_singleton] at this
    subst this
    simp
  seed_stable := lineSystem.seed_stable

theorem twoTypeSystem_temperatureOne : twoTypeSystem.TemperatureOne := rfl

/-- The line steps, read in the two-type system (same glue). -/
theorem pt_step₂ (k : ℤ) :
    PositiveRouteStep twoTypeSystem.glue.interactionLaw (pt k, lineTile) (pt (k + 1), lineTile) :=
  pt_step k

/-- The positive step `(1, lineTile) → (2, halfTile)` (the child's glued negative face meets
the parent's positive face). -/
theorem half_step :
    PositiveRouteStep twoTypeSystem.glue.interactionLaw (pt 1, lineTile) (pt 2, halfTile) := by
  refine ⟨⟨0, AxisSign.negative⟩, ?_, ?_⟩
  · funext j
    fin_cases j
    simp [pt, Position.translate, Direction.step, AxisSign.coefficient]
  · change 0 < bondStrength lineSystem.glue.interactionLaw halfTile lineTile _
    simp [bondStrength, lineSystem, lineTile, halfTile, GluePhysics.interactionLaw,
      GluePhysics.bond]

/-- The all-`lineTile` path `1, 2` in the two-type system. -/
def twoPath₂ : TypedPath 1 twoTypeSystem.glue.interactionLaw where
  nodes := [(pt 1, lineTile), (pt 2, lineTile)]
  ne_nil := by simp
  simple := by
    refine ⟨?_, List.IsChain.cons_cons ?_ (List.isChain_singleton _)⟩
    · simp [TypedWord.positions, pt]
    · simpa using pt_step₂ 1

theorem twoPath₂_anchored : SeedAnchored twoTypeSystem seedNode twoPath₂ where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, twoPath₂, TypedPath.head] using pt_step₂ 0
  inventory := by
    intro n hn
    simp only [twoPath₂, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> simp [twoTypeSystem]
  vacant := by
    intro n hn
    simp only [twoPath₂, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact pt_vacant (by decide)
    · exact pt_vacant (by decide)

/-- The mixed reference path `(1, lineTile), (2, halfTile)`. -/
def mixedPath : TypedPath 1 twoTypeSystem.glue.interactionLaw where
  nodes := [(pt 1, lineTile), (pt 2, halfTile)]
  ne_nil := by simp
  simple := by
    refine ⟨?_, List.IsChain.cons_cons half_step (List.isChain_singleton _)⟩
    simp [TypedWord.positions, pt]

/-- **PATH3 early stop is non-vacuous.**  Grow `(1, lineTile), (2, lineTile)` from the seed
(PATH2) to a finitely produced `α`.  Replaying the mixed reference `(1, lineTile),
(2, halfTile)` from the seed node against `α` stops early: the recorded prefix is shorter than
the reference (`|F| < |E|`), and `E[|F|]` sits at a position occupied in `α` by a different
tile type — the `F ≠ E` branch of `compatiblePrefix_replay` fires. -/
example : ∃ α : twoTypeSystem.State, twoTypeSystem.FiniteProduces twoTypeSystem.seedState α ∧
    ∃ hlt : (compatiblePrefix α.1 mixedPath.nodes).length < mixedPath.nodes.length,
      ∃ t, α.1 (mixedPath.nodes[(compatiblePrefix α.1 mixedPath.nodes).length]'hlt).1 = some t ∧
        t ≠ (mixedPath.nodes[(compatiblePrefix α.1 mixedPath.nodes).length]'hlt).2 := by
  rcases anchored_placementRun twoTypeSystem twoTypeSystem_temperatureOne twoPath₂_anchored with
    ⟨α, _, hprod, hplaced, _⟩
  have hsub := hprod.isSubconfiguration twoTypeSystem
  have hα2 : α.1 (pt 2) = some lineTile := hplaced (pt 2, lineTile) (by simp [twoPath₂])
  have hlt : (compatiblePrefix α.1 mixedPath.nodes).length < mixedPath.nodes.length := by
    by_contra hge
    have hpre := compatiblePrefix_prefix α.1 mixedPath.nodes
    have heq : compatiblePrefix α.1 mixedPath.nodes = mixedPath.nodes :=
      hpre.eq_of_length (le_antisymm hpre.length_le (by omega))
    have hag := compatiblePrefix_agrees α.1 mixedPath.nodes (pt 2, halfTile)
      (by rw [heq]; simp [mixedPath])
    exact lineTile_ne_halfTile (hag lineTile hα2)
  rcases compatiblePrefix_replay twoTypeSystem twoTypeSystem_temperatureOne α seedNode mixedPath
      (hsub _ _ seedNode_occupied) (by simpa [seedNode, mixedPath, TypedPath.head] using pt_step₂ 0)
      (by
        intro n hn
        simp only [mixedPath, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl <;> simp [twoTypeSystem]) with
    ⟨_, _, _, _, _, _, _, _, _, hnext, _⟩
  exact ⟨α, hprod, hlt, hnext hlt⟩

end Example

end Paths
end ATAM
end Tile
