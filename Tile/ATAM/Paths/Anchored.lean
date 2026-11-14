/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Typed
import Tile.ATAM.SingletonRoot

/-!
# Anchored typed paths: replay and ancestry

Plan §7.3 ("Anchoring and seeded replay") and §7.10 row `ATAM/Paths/Anchored`.

A typed path `P` is *anchored at a legal state `α` through `parent`* when every node of
`P` uses an inventory tile and is vacant in `α`, the node `parent` is occupied in `α` with
its exact tile, and there is an oriented positive core bond from `parent` to the first
node of `P`.  "Seed-anchored" means anchored at `S.seedState`.

* **PATH2** (`anchored_placementRun`): at temperature one an anchored path is an exact
  chronological `PlacementRun` from `α` with placement list `P`, and the result is
  `α ∪ asm P`: every node of `P` is placed with its tile, every other cell is unchanged.
  Ray version (`anchored_omegaRun`): an anchored ray gives a genuine omega assembly
  sequence from `α` whose limit is exactly `α ∪ ray`.
* **PATH4** (`produced_existsAnchoredPath`): at temperature one, every tile `(v, t)` of a
  finitely or omega produced state `β` with `v` outside the seed support ends a
  seed-anchored typed path all of whose nodes are tiles of `β`.  Construction: take the
  simple binding-graph path from a seed cell to `v` (`Produces.seedBondPath`) and keep the
  part after its last seed vertex, reading tiles from `β`.  The resulting chronology is a
  new seeded replay, not the original birth order (P r01 R9/R10 adapter).

## Exported declarations (plan §7.10 row `ATAM/Paths/Anchored`)

* `Tile.ATAM.Paths.Anchored`, `Tile.ATAM.Paths.SeedAnchored`, `Tile.ATAM.Paths.Anchored.take`
  — anchoring at a state, and its preservation by nonempty prefixes [PATH2, PATH6 adapter].
* `Tile.ATAM.Paths.anchored_placementRun` — PATH2, finite form.
* `Tile.ATAM.Paths.RayAnchored`, `Tile.ATAM.Paths.anchored_omegaRun` — PATH2, ray form.
* `Tile.ATAM.Paths.produced_existsAnchoredPath` — PATH4.
* `Tile.ATAM.Paths.exists_anchored_of_walk` — PATH4 walk-level extraction.
* Non-vacuity examples in `Tile.ATAM.Paths.Example`: `lineSystem` (dimension one, one
  tile type whose two faces carry one strength-one glue, singleton seed at `0`,
  temperature one), the anchored path `twoPath` (cells 1, 2), the anchored ray `ray`
  (cells 1, 2, 3, …), PATH2 applied to both and PATH4 applied to the PATH2 result.
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- `P` is anchored at the legal state `α` through the node `parent`: inventory nodes,
vacant in `α`, `parent` occupied in `α` with its tile, and a positive core bond from
`parent` to the first node of `P`. -/
structure Anchored (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) : Prop where
  parent_occupied : α.1 parent.1 = some parent.2
  parent_step : PositiveRouteStep S.glue.interactionLaw parent P.head
  inventory : ∀ n ∈ P.nodes, n.2 ∈ S.tileSet
  vacant : ∀ n ∈ P.nodes, Configuration.Vacant α.1 n.1

/-- Anchoring at the seed state. -/
abbrev SeedAnchored (S : System d Label) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) : Prop :=
  Anchored S S.seedState parent P

/-- A nonempty prefix of an anchored path is anchored through the same parent (used for
first-height prefixes, PATH6). -/
theorem Anchored.take {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
    {P : TypedPath d S.glue.interactionLaw} (h : Anchored S α parent P) (n : ℕ)
    (hn : 0 < n) : Anchored S α parent (P.take n hn) where
  parent_occupied := h.parent_occupied
  parent_step := by rw [TypedPath.take_head]; exact h.parent_step
  inventory := fun x hx => h.inventory x (P.take_subset n hn x hx)
  vacant := fun x hx => h.vacant x (P.take_subset n hn x hx)

/-! ## PATH2: finite anchored replay -/

/-- **PATH2 (finite).** At temperature one, a path anchored at a legal state `α` is
realised by an exact chronological `PlacementRun` from `α` whose placement list is the
node list of `P`.  The final state `β` satisfies `β = α ∪ asm P`: each node is placed with
its tile and every cell off `P` is unchanged. -/
theorem anchored_placementRun (S : System d Label) (htemperature : S.TemperatureOne)
    {α : S.State} {parent : Node d (GluePort Label)}
    {P : TypedPath d S.glue.interactionLaw} (h : Anchored S α parent P) :
    ∃ β : S.State,
      S.PlacementRun α (P.nodes.map (System.placementOfNode S)) β ∧
        S.FiniteProduces α β ∧
          (∀ n ∈ P.nodes, β.1 n.1 = some n.2) ∧
            ∀ p, p ∉ P.nodes.map Prod.fst → β.1 p = α.1 p := by
  have hchain : PositiveLabeledPath S.glue.interactionLaw parent P.nodes := by
    rw [positiveLabeledPath_iff_isChain, List.isChain_cons]
    refine ⟨?_, P.chain⟩
    intro y hy
    rw [List.head?_eq_head P.ne_nil, Option.mem_some_iff] at hy
    subst y
    exact h.parent_step
  rcases System.placementRunPositivePath S htemperature α parent P.nodes
      h.parent_occupied hchain P.nodup h.inventory h.vacant with
    ⟨β, hrun, hplaced, hoff⟩
  exact ⟨β, hrun, hrun.toFiniteProduces S, hplaced, hoff⟩

/-! ## PATH2: anchored rays and omega replay -/

/-- A ray anchored at `α` through `parent`. -/
structure RayAnchored (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (r : TypedRay d S.glue.interactionLaw) : Prop where
  parent_occupied : α.1 parent.1 = some parent.2
  parent_step : PositiveRouteStep S.glue.interactionLaw parent (r.node 0)
  inventory : ∀ n, (r.node n).2 ∈ S.tileSet
  vacant : ∀ n, Configuration.Vacant α.1 (r.node n).1

namespace RayAnchored

variable {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
  {r : TypedRay d S.glue.interactionLaw}

/-- The stage invariant: after `n` steps exactly the first `n` ray nodes were added. -/
structure Stage (S : System d Label) (α : S.State) (r : TypedRay d S.glue.interactionLaw)
    (n : ℕ) (s : S.State) : Prop where
  placed : ∀ k < n, s.1 (r.node k).1 = some (r.node k).2
  off : ∀ p, (∀ k < n, (r.node k).1 ≠ p) → s.1 p = α.1 p

/-- The node attached to the `n`-th ray node. -/
def stepParent (parent : Node d (GluePort Label)) (r : TypedRay d S.glue.interactionLaw) :
    ℕ → Node d (GluePort Label)
  | 0 => parent
  | k + 1 => r.node k

theorem canAttach (h : RayAnchored S α parent r) (htemperature : S.TemperatureOne)
    {n : ℕ} {s : S.State} (hs : Stage S α r n s) :
    S.CanAttach s (r.node n).1 (r.node n).2 := by
  have hvac : Configuration.Vacant s.1 (r.node n).1 := by
    unfold Configuration.Vacant
    rw [hs.off]
    · exact h.vacant n
    · intro k hk heq
      exact absurd (r.positionsInjective heq) (by omega)
  cases n with
  | zero =>
      have hpar : s.1 parent.1 = some parent.2 := by
        rw [hs.off parent.1 (fun k hk => absurd hk (Nat.not_lt_zero k))]
        exact h.parent_occupied
      exact System.CanAttach.of_positiveRouteStep S htemperature s hpar
        (h.inventory 0) hvac h.parent_step
  | succ k =>
      exact System.CanAttach.of_positiveRouteStep S htemperature s
        (hs.placed k (Nat.lt_succ_self k)) (h.inventory (k + 1)) hvac (r.step k)

theorem stage_succ (h : RayAnchored S α parent r) (htemperature : S.TemperatureOne)
    {n : ℕ} {s : S.State} (hs : Stage S α r n s) :
    Stage S α r (n + 1)
      (S.attachState s (r.node n).1 (r.node n).2 (h.canAttach htemperature hs)) := by
  constructor
  · intro k hk
    rw [S.attachState_val]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · have hne : (r.node k).1 ≠ (r.node n).1 := fun heq =>
        absurd (r.positionsInjective heq) (by omega)
      rw [Configuration.place_of_ne s.1 _ hne]
      exact hs.placed k hk
    · exact Configuration.place_same s.1 _ _
  · intro p hp
    rw [S.attachState_val]
    have hne : p ≠ (r.node n).1 := fun heq => hp n (Nat.lt_succ_self n) heq.symm
    rw [Configuration.place_of_ne s.1 _ hne]
    exact hs.off p (fun k hk => hp k (Nat.lt_succ_of_lt hk))

/-- The recursively constructed stages of the anchored-ray omega sequence. -/
noncomputable def stages (h : RayAnchored S α parent r) (htemperature : S.TemperatureOne) :
    (n : ℕ) → {s : S.State // Stage S α r n s}
  | 0 => ⟨α, ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => rfl⟩⟩
  | n + 1 =>
      let s := stages h htemperature n
      ⟨S.attachState s.1 (r.node n).1 (r.node n).2 (h.canAttach htemperature s.2),
        h.stage_succ htemperature s.2⟩

/-- The omega assembly sequence that attaches the ray nodes in order. -/
noncomputable def omegaSequence (h : RayAnchored S α parent r)
    (htemperature : S.TemperatureOne) : S.OmegaSequence α where
  state n := (h.stages htemperature n).1
  start := rfl
  step n := S.canAttach_oneStep _ _ _ _

end RayAnchored

/-- **PATH2 (ray).** At temperature one, a typed ray anchored at a legal state `α` gives
a genuine omega assembly sequence from `α`: stage `n` is `α` plus the first `n` ray nodes,
and the limit is exactly `α ∪ ray` (each ray node placed with its tile, every other cell
as in `α`).  In particular `α` omega-produces that limit. -/
theorem anchored_omegaRun (S : System d Label) (htemperature : S.TemperatureOne)
    {α : S.State} {parent : Node d (GluePort Label)}
    {r : TypedRay d S.glue.interactionLaw} (h : RayAnchored S α parent r) :
    ∃ run : S.OmegaSequence α,
      (∀ n, (∀ k < n, (run.state n).1 (r.node k).1 = some (r.node k).2) ∧
          ∀ p, (∀ k < n, (r.node k).1 ≠ p) → (run.state n).1 p = α.1 p) ∧
        S.OmegaProduces α (run.limitState S) ∧
          (∀ n, (run.limitState S).1 (r.node n).1 = some (r.node n).2) ∧
            ∀ p, (∀ n, (r.node n).1 ≠ p) → (run.limitState S).1 p = α.1 p := by
  let run := h.omegaSequence htemperature
  have hstage : ∀ n, RayAnchored.Stage S α r n (run.state n) :=
    fun n => (h.stages htemperature n).2
  refine ⟨run, fun n => ⟨(hstage n).placed, (hstage n).off⟩, ⟨run, rfl⟩, ?_, ?_⟩
  · intro n
    rw [System.OmegaSequence.limitState_val]
    exact run.stage_le_limitRaw S (n + 1) _ _ ((hstage (n + 1)).placed n (Nat.lt_succ_self n))
  · intro p hp
    rw [System.OmegaSequence.limitState_val]
    cases hα : α.1 p with
    | some t =>
        have h0 : (run.state 0).1 p = some t := by
          rw [(hstage 0).off p (fun k hk => absurd hk (Nat.not_lt_zero k))]
          exact hα
        exact run.stage_le_limitRaw S 0 p t h0
    | none =>
        cases hlim : run.limitRaw S p with
        | none => rfl
        | some t =>
            rcases (run.limitRaw_eq_some_iff S p t).mp hlim with ⟨n, hn⟩
            rw [(hstage n).off p (fun k _ => hp k), hα] at hn
            exact absurd hn (by simp)

/-! ## PATH4: ancestry extraction -/

/-- A positive bond makes both endpoints occupied; the right endpoint's tile. -/
theorem bonded_exists_right {law : Model.InteractionLaw (GluePort Label)}
    {β : RawAssembly d (GluePort Label)} {x y : Position d} (h : Bonded law β x y) :
    ∃ t, β y = some t := by
  rcases h with ⟨f, _, hnb, hpos⟩
  rcases exists_neighbor_tile_of_positiveBond hpos with ⟨t, ht⟩
  exact ⟨t, hnb ▸ ht⟩

/-- **PATH4 (walk form).** Let `β` contain the seed.  A simple binding-graph walk of `β`
from a non-seed cell `x` (tile `tx`) to a seed cell yields a seed-anchored typed path
ending at `(x, tx)` whose nodes are tiles of `β` lying on the walk.  The cut is at the
first seed vertex met from `x`, i.e. after the last seed vertex of the reversed walk. -/
theorem exists_anchored_of_walk (S : System d Label) {β : S.State}
    (hseed : Configuration.IsSubconfiguration S.seed β.1) {x root : Position d}
    (w : (bindingGraph S.glue.interactionLaw β.1).Walk x root) :
    w.IsPath → root ∈ S.seed.support → x ∉ S.seed.support → ∀ tx, β.1 x = some tx →
      ∃ parent, ∃ P : TypedPath d S.glue.interactionLaw,
        SeedAnchored S parent P ∧ P.last = (x, tx) ∧
          (∀ n ∈ P.nodes, β.1 n.1 = some n.2) ∧ ∀ n ∈ P.nodes, n.1 ∈ w.support := by
  induction w with
  | nil =>
      intro _ hroot hx
      exact absurd hroot hx
  | @cons x y root hadj rest ih =>
      intro hpath hroot hx tx htx
      rw [SimpleGraph.Walk.cons_isPath_iff] at hpath
      have hbond : Bonded S.glue.interactionLaw β.1 x y := hadj
      rcases bonded_exists_right hbond with ⟨ty, hty⟩
      have hstep : PositiveRouteStep S.glue.interactionLaw (y, ty) (x, tx) :=
        PositiveRouteStep.of_bonded hty htx hbond.symm
      have hxvac : Configuration.Vacant S.seedState.1 x := by
        change S.seed x = none
        simpa [Configuration.support] using hx
      have hxinv : tx ∈ S.tileSet := β.2.1 x tx htx
      by_cases hy : y ∈ S.seed.support
      · -- `y` is the anchor: the path is the single node `(x, tx)`.
        obtain ⟨ty', hty'⟩ : ∃ t, S.seed y = some t := Option.ne_none_iff_exists'.mp hy
        have hteq : ty' = ty := Configuration.value_unique (hseed y ty' hty') hty
        subst hteq
        refine ⟨(y, ty'), TypedPath.single (x, tx), ⟨hty', hstep, ?_, ?_⟩, rfl, ?_, ?_⟩
        · intro n hn
          rw [TypedPath.single_nodes, List.mem_singleton] at hn
          subst hn
          exact hxinv
        · intro n hn
          rw [TypedPath.single_nodes, List.mem_singleton] at hn
          subst hn
          exact hxvac
        · intro n hn
          rw [TypedPath.single_nodes, List.mem_singleton] at hn
          subst hn
          exact htx
        · intro n hn
          rw [TypedPath.single_nodes, List.mem_singleton] at hn
          subst hn
          simp
      · rcases ih hpath.1 hroot hy ty hty with
          ⟨parent, Q, hQ, hQlast, hQβ, hQw⟩
        have hdisj : ∀ a ∈ Q.nodes.positions,
            ∀ b ∈ (TypedPath.single (law := S.glue.interactionLaw) (x, tx)).nodes.positions,
              a ≠ b := by
          intro a ha b hb hab
          simp only [TypedPath.single_nodes, TypedWord.positions_cons,
            TypedWord.positions_nil, List.mem_singleton] at hb
          subst hb hab
          rcases TypedWord.mem_positions.mp ha with ⟨n, hn, hnpos⟩
          exact hpath.2 (hnpos ▸ hQw n hn)
        have hseam : PositiveRouteStep S.glue.interactionLaw Q.last
            (TypedPath.single (law := S.glue.interactionLaw) (x, tx)).head := by
          rw [hQlast, TypedPath.single_head]
          exact hstep
        refine ⟨parent, Q.append _ hdisj hseam, ⟨hQ.parent_occupied, ?_, ?_, ?_⟩,
          ?_, ?_, ?_⟩
        · rw [TypedPath.append_head]
          exact hQ.parent_step
        · intro n hn
          rw [TypedPath.append_nodes, List.mem_append] at hn
          rcases hn with hn | hn
          · exact hQ.inventory n hn
          · rw [TypedPath.single_nodes, List.mem_singleton] at hn
            subst hn
            exact hxinv
        · intro n hn
          rw [TypedPath.append_nodes, List.mem_append] at hn
          rcases hn with hn | hn
          · exact hQ.vacant n hn
          · rw [TypedPath.single_nodes, List.mem_singleton] at hn
            subst hn
            exact hxvac
        · rw [TypedPath.append_last, TypedPath.single_last]
        · intro n hn
          rw [TypedPath.append_nodes, List.mem_append] at hn
          rcases hn with hn | hn
          · exact hQβ n hn
          · rw [TypedPath.single_nodes, List.mem_singleton] at hn
            subst hn
            exact htx
        · intro n hn
          rw [SimpleGraph.Walk.support_cons]
          rw [TypedPath.append_nodes, List.mem_append] at hn
          rcases hn with hn | hn
          · exact List.mem_cons_of_mem _ (hQw n hn)
          · rw [TypedPath.single_nodes, List.mem_singleton] at hn
            subst hn
            exact List.mem_cons_self

/-- **PATH4.** At temperature one, let `β` be finitely or omega produced from the seed and
let `(v, t)` be a tile of `β` with `v` outside the seed support.  Then there is a
seed-anchored typed path (inventory tiles, vacant in the seed, positive bond from an
occupied seed node to its first node) ending at exactly `(v, t)`, all of whose nodes are
tiles of `β`. -/
theorem produced_existsAnchoredPath (S : System d Label) (htemperature : S.TemperatureOne)
    {β : S.State} (hβ : S.Produces S.seedState β) {v : Position d}
    {t : TileType d (GluePort Label)} (hv : β.1 v = some t) (hseed : v ∉ S.seed.support) :
    ∃ parent, ∃ P : TypedPath d S.glue.interactionLaw,
      SeedAnchored S parent P ∧ P.last = (v, t) ∧ ∀ n ∈ P.nodes, β.1 n.1 = some n.2 := by
  have hvsupp : v ∈ β.1.support := by simp [Configuration.support, hv]
  rcases System.Produces.seedBondPath S htemperature hβ hvsupp with ⟨root, hroot, ⟨path⟩⟩
  have hsub : Configuration.IsSubconfiguration S.seed β.1 :=
    System.Produces.isSubconfiguration S hβ
  rcases exists_anchored_of_walk S hsub path.reverse.1 path.reverse.2 hroot hseed t hv with
    ⟨parent, P, hP, hlast, hβP, _⟩
  exact ⟨parent, P, hP, hlast, hβP⟩

/-! ## Non-vacuity: a one-dimensional line system -/

namespace Example

/-- The unique tile type of the line system: both faces carry glue `()`. -/
def lineTile : TileType 1 (GluePort Unit) := fun _ => some ()

/-- One tile type, glue `()` of strength one, singleton seed at `0`, temperature one. -/
def lineSystem : System 1 Unit where
  glue := ⟨fun _ => 1⟩
  tileSet := {lineTile}
  seed := System.SingletonRoot.raw 0 lineTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton 0
  seed_isAssembly := System.SingletonRoot.raw_isAssembly 0 lineTile
  seed_usesOnly := by
    intro p c hc
    by_cases hp : p = 0
    · subst hp
      rw [System.SingletonRoot.raw_root] at hc
      cases hc
      exact Finset.mem_singleton_self _
    · rw [System.SingletonRoot.raw_of_ne lineTile hp] at hc
      cases hc
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ 0 lineTile)

theorem lineSystem_temperatureOne : lineSystem.TemperatureOne := rfl

/-- The point `k` of the line. -/
def pt (k : ℤ) : Position 1 := ![k]

theorem pt_injective : Function.Injective pt := by
  intro a b h
  simpa [pt] using congrFun h 0

theorem pt_step (k : ℤ) :
    PositiveRouteStep lineSystem.glue.interactionLaw (pt k, lineTile) (pt (k + 1), lineTile) := by
  refine ⟨⟨0, AxisSign.negative⟩, ?_, ?_⟩
  · funext j
    fin_cases j
    simp [pt, Position.translate, Direction.step, AxisSign.coefficient]
  · simp [bondStrength, lineSystem, lineTile, GluePhysics.interactionLaw, GluePhysics.bond]

theorem pt_vacant {k : ℤ} (hk : k ≠ 0) :
    Configuration.Vacant lineSystem.seedState.1 (pt k) := by
  change System.SingletonRoot.raw 0 lineTile (pt k) = none
  apply System.SingletonRoot.raw_of_ne
  intro h
  apply hk
  simpa [pt] using congrFun h 0

/-- The seed node `(0, lineTile)`. -/
def seedNode : Node 1 (GluePort Unit) := (pt 0, lineTile)

theorem seedNode_occupied : lineSystem.seedState.1 seedNode.1 = some seedNode.2 := by
  change System.SingletonRoot.raw 0 lineTile (pt 0) = some lineTile
  have : pt 0 = 0 := by funext j; fin_cases j; rfl
  rw [this]
  exact System.SingletonRoot.raw_root 0 lineTile

/-- The two-node path `1, 2`. -/
def twoPath : TypedPath 1 lineSystem.glue.interactionLaw where
  nodes := [(pt 1, lineTile), (pt 2, lineTile)]
  ne_nil := by simp
  simple := by
    refine ⟨?_, List.IsChain.cons_cons ?_ (List.isChain_singleton _)⟩
    · simp [TypedWord.positions, pt]
    · simpa using pt_step 1

theorem twoPath_anchored : SeedAnchored lineSystem seedNode twoPath where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, twoPath, TypedPath.head] using pt_step 0
  inventory := by
    intro n hn
    simp only [twoPath, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact Finset.mem_singleton_self _
  vacant := by
    intro n hn
    simp only [twoPath, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact pt_vacant (by decide)
    · exact pt_vacant (by decide)

/-- PATH2 applies to `twoPath`, and PATH4 recovers an anchored path to its last tile. -/
example : ∃ parent, ∃ P : TypedPath 1 lineSystem.glue.interactionLaw,
    SeedAnchored lineSystem parent P ∧ P.last = (pt 2, lineTile) := by
  rcases anchored_placementRun lineSystem lineSystem_temperatureOne twoPath_anchored with
    ⟨β, _, hprod, hplaced, _⟩
  rcases produced_existsAnchoredPath lineSystem lineSystem_temperatureOne
      (β := β) (Or.inl hprod) (v := pt 2) (t := lineTile)
      (hplaced (pt 2, lineTile) (by simp [twoPath]))
      (fun hmem => hmem (pt_vacant (k := 2) (by decide))) with
    ⟨parent, P, hP, hlast, _⟩
  exact ⟨parent, P, hP, hlast⟩

/-- The ray `1, 2, 3, …`. -/
def ray : TypedRay 1 lineSystem.glue.interactionLaw where
  node n := (pt (n + 1), lineTile)
  injective := by
    intro a b h
    have := pt_injective h
    omega
  step n := by
    have := pt_step ((n : ℤ) + 1)
    simpa [add_assoc] using this

theorem ray_anchored : RayAnchored lineSystem lineSystem.seedState seedNode ray where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, ray] using pt_step 0
  inventory := fun _ => Finset.mem_singleton_self _
  vacant := fun n => pt_vacant (by omega)

/-- PATH2 (ray) applies: the seed omega-produces seed ∪ ray. -/
example : ∃ β, lineSystem.OmegaProduces lineSystem.seedState β ∧
    ∀ n : ℕ, β.1 (pt (n + 1)) = some lineTile := by
  rcases anchored_omegaRun lineSystem lineSystem_temperatureOne ray_anchored with
    ⟨run, _, hprod, hplaced, _⟩
  exact ⟨_, hprod, hplaced⟩

end Example

end Paths
end ATAM
end Tile
