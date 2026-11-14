/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# THEOREM N-LARGE for the MW17 Section 6 node

If a planar system `S` simulates the flipped-L system `T_N` at block size `m` in the node's
tile-type-level sense (`EquivalentProductions` with the same-dimension slice), then
`N + 3 ≤ |S.tileSet| ^ (m^2)`.

Proof (cold audit a cold audit, sections 2-4).  Only the completeness half of
`producible_images` and the validity field of the representation are used.

1. `FlippedL.exists_prefix_state`: the `N + 3`-tile prefix of the flipped L (seed, the `N` arm
   tiles, the corner and one column tile) is the value set of a producible state of `T_N`.  It is
   built by `replayPositivePath` from the seed state along the explicit positive-bond route.
2. Completeness gives a source producible `α` whose canonical blocks at these `N + 3`
   positions decode to `N + 3` pairwise distinct target tile types
   (`FlippedL.prefixVal_injective`).
3. `card_le_of_distinct_decodes`: complete every block content of `α` by a fixed inventory tile.
   Two positions with equal completions would give two contents with a common extension and
   distinct decoded values, contradicting `Representation.decode_eq_of_common_extension`.  So the
   completion map is injective into `Offset 2 m → S.tileSet`, of cardinality `q ^ (m^2)`.

Corollaries: the conclusion of `MW17.section6_blocker` holds (its hypotheses are inconsistent)
whenever `|S.tileSet| ^ (m^2) < N + 3`, in particular for `m = 1` under the node's
`20 * (|S.tileSet| + 1) ≤ N`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w x

/-! ## 1. Pigeonhole over completed block contents -/

/-- If the blocks of one legal source state at the positions `pos i` decode to pairwise
distinct values `val i`, then there are at most `|S.tileSet| ^ (m^2)` such positions (given at
least two of them; with an empty inventory every block is empty, so two positions already
contradict distinctness). -/
theorem card_le_of_distinct_decodes {Label : Type v} [DecidableEq Label]
    {Y : Type w} (S : System 2 Label) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label)) Y)
    (α : S.State) {ι : Type x} [Fintype ι] (pos : ι → Pos) (val : ι → Y)
    (hinj : Function.Injective val)
    (hdec : ∀ i, R.decode (extract m α.1 (pos i)) = some (val i))
    (htwo : 1 < Fintype.card ι) :
    Fintype.card ι ≤ S.tileSet.card ^ ((m : ℕ) ^ 2) := by
  classical
  rcases S.tileSet.eq_empty_or_nonempty with hempty | ⟨t0, ht0⟩
  · exfalso
    have hnone : ∀ p, α.1 p = none := by
      intro p
      cases hp : α.1 p with
      | none => rfl
      | some t =>
          have hmem := α.2.1 p t hp
          rw [hempty] at hmem
          simp at hmem
    have hext : ∀ i, extract m α.1 (pos i) = Configuration.empty := by
      intro i
      funext r
      exact hnone _
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card htwo
    apply hij
    apply hinj
    have hi := hdec i
    have hj := hdec j
    rw [hext] at hi hj
    exact Option.some.inj (hi.symm.trans hj)
  · let fillT : ι → Offset 2 m → TileType 2 (GluePort Label) :=
      fun i r => (extract m α.1 (pos i) r).getD t0
    have hfill : ∀ i r t, extract m α.1 (pos i) r = some t → fillT i r = t := by
      intro i r t h
      simp only [fillT, h, Option.getD_some]
    have hmem : ∀ i r, fillT i r ∈ S.tileSet := by
      intro i r
      cases h : extract m α.1 (pos i) r with
      | none =>
          simp only [fillT, h, Option.getD_none]
          exact ht0
      | some t =>
          rw [hfill i r t h]
          exact α.2.1 _ t h
    let F : ι → (Offset 2 m → S.tileSet) := fun i r => ⟨fillT i r, hmem i r⟩
    have hFinj : Function.Injective F := by
      intro i j hF
      have hval : ∀ r, fillT i r = fillT j r := fun r =>
        congrArg Subtype.val (congrFun hF r)
      let joint : Content 2 m (TileType 2 (GluePort Label)) := fun r => some (fillT i r)
      have hi : Configuration.IsSubconfiguration (extract m α.1 (pos i)) joint := by
        intro r t ht
        simp only [joint, hfill i r t ht]
      have hj : Configuration.IsSubconfiguration (extract m α.1 (pos j)) joint := by
        intro r t ht
        simp only [joint, hval r, hfill j r t ht]
      exact hinj (R.decode_eq_of_common_extension hi hj (hdec i) (hdec j))
    have hcard : Fintype.card (Offset 2 m → S.tileSet) =
        S.tileSet.card ^ ((m : ℕ) ^ 2) := by
      simp only [Offset, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [← hcard]
    exact Fintype.card_le_of_injective F hFinj

/-! ## 2. The `N + 3`-tile prefix of the flipped L is producible -/

namespace FlippedL

variable (N : ℕ)

/-- Position `(k + 1, 0)` of the arm tile `h_k`. -/
def armPos (k : ℕ) : Pos := ![(k : ℤ) + 1, 0]

/-- Position `(N + 1, 0)` of the corner tile. -/
def cornerPos : Pos := ![(N : ℤ) + 1, 0]

/-- Position `(N + 1, 1)` of the first column tile. -/
def columnPos : Pos := ![(N : ℤ) + 1, 1]

/-- The labelled arm node `((k + 1, 0), h_k)`. -/
def armNode (k : ℕ) : Pos × TileType 2 (GluePort (Label.{u} N)) := (armPos k, armTile N k)

/-- The route after the seed: the `N` arm tiles, the corner, one column tile. -/
def prefixTail : List (Pos × TileType 2 (GluePort (Label.{u} N))) :=
  (List.range' 0 N).map (armNode.{u} N) ++
    [(cornerPos N, cornerTile.{u} N), (columnPos N, columnTile.{u} N)]

theorem translate_west_step (x y : ℤ) :
    Position.translate west.step (![x + 1, y] : Pos) = ![x, y] := by
  funext i
  fin_cases i <;>
    simp [Position.translate, Direction.step, west, AxisSign.coefficient]

theorem translate_south_step (x : ℤ) :
    Position.translate south.step (![x, 1] : Pos) = ![x, 0] := by
  funext i
  fin_cases i <;>
    simp [Position.translate, Direction.step, south, AxisSign.coefficient]

/-- A positive route step of `T_N` from matching glues on facing sides. -/
theorem routeStep {parent child : Pos × TileType 2 (GluePort (Label.{u} N))}
    (dir : Direction 2) (g : Label.{u} N)
    (hpos : Position.translate dir.step child.1 = parent.1)
    (hc : child.2 dir = some g) (hp : parent.2 dir.opposite = some g) :
    PositiveRouteStep (system.{u} N).glue.interactionLaw parent child := by
  refine ⟨dir, hpos, ?_⟩
  show 0 < (system.{u} N).glue.bond (child.2 dir) (parent.2 dir.opposite)
  rw [hc, hp, GluePhysics.bond_same]
  exact Nat.one_pos

/-- The route from a parent at `(a, 0)` with east glue `g_a` through the arm tiles
`h_a, ..., h_{N-1}`, the corner and one column tile is a positive labelled path. -/
theorem chain_from (n a : ℕ) (hna : a + n = N)
    (parent : Pos × TileType 2 (GluePort (Label.{u} N)))
    (hpos : parent.1 = ![(a : ℤ), 0]) (heast : parent.2 east = some (glue.{u} N a)) :
    PositiveLabeledPath (system.{u} N).glue.interactionLaw parent
      ((List.range' a n).map (armNode.{u} N) ++
        [(cornerPos N, cornerTile.{u} N), (columnPos N, columnTile.{u} N)]) := by
  induction n generalizing a parent with
  | zero =>
      have ha : a = N := by omega
      rw [ha] at hpos heast
      simp only [List.range'_zero, List.map_nil, List.nil_append]
      refine .cons (routeStep N west (glue.{u} N N) ?_ rfl heast)
        (.cons (routeStep N south (glue.{u} N (N + 1)) ?_ rfl rfl) (.nil _))
      · rw [hpos]
        exact translate_west_step _ _
      · exact translate_south_step _
  | succ n ih =>
      rw [List.range'_succ, List.map_cons, List.cons_append]
      refine .cons (routeStep N west (glue.{u} N a) ?_ rfl heast)
        (ih (a + 1) (by omega) _ ?_ rfl)
      · rw [hpos]
        exact translate_west_step _ _
      · show armPos a = _
        simp [armPos]

theorem armPos_zero_ne (k : ℕ) : armPos k ≠ Position.origin := by
  intro h
  have h0 := congrFun h 0
  simp [armPos] at h0
  omega

theorem cornerPos_ne_origin : cornerPos N ≠ Position.origin := by
  intro h
  have h0 := congrFun h 0
  simp [cornerPos] at h0
  omega

theorem columnPos_ne_origin : columnPos N ≠ Position.origin := by
  intro h
  have h0 := congrFun h 0
  simp [columnPos] at h0
  omega

theorem prefixTail_ne_origin :
    ∀ node ∈ prefixTail.{u} N, node.1 ≠ Position.origin := by
  intro node hnode
  simp only [prefixTail, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hnode
  rcases hnode with ⟨k, _, rfl⟩ | rfl | rfl
  · exact armPos_zero_ne k
  · exact cornerPos_ne_origin N
  · exact columnPos_ne_origin N

theorem prefixTail_nodup : ((prefixTail.{u} N).map Prod.fst).Nodup := by
  have hmap : (prefixTail.{u} N).map Prod.fst =
      (List.range' 0 N).map armPos ++ [cornerPos N, columnPos N] := by
    simp [prefixTail, armNode, Function.comp_def]
  rw [hmap, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.map (fun k k' h => ?_) (List.nodup_range' 1)
    have h0 := congrFun h 0
    simp [armPos] at h0
    exact h0
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    intro hmem
    have hc : cornerPos N = columnPos N := by simpa using hmem
    have h1 := congrFun hc 1
    simp [cornerPos, columnPos] at h1
  · intro a ha b hb hab
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_range'_1] at hk
    have h0 := congrFun hab 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp [armPos, cornerPos, columnPos] at h0 <;> omega

theorem prefixTail_inventory :
    ∀ node ∈ prefixTail.{u} N, node.2 ∈ (system.{u} N).tileSet := by
  intro node hnode
  simp only [prefixTail, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hnode
  show node.2 ∈ tileSet N
  rcases hnode with ⟨k, hk, rfl⟩ | rfl | rfl
  · rw [List.mem_range'_1] at hk
    simp only [armNode, tileSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩))
  · simp [tileSet]
  · simp [tileSet]

theorem seedState_val : (system.{u} N).seedState.1 = seed.{u} N := rfl

/-- **FlippedL producibility.**  The `N + 3`-tile prefix of the flipped L (seed at the origin,
arm tiles `h_k` at `(k + 1, 0)` for `k < N`, the corner at `(N + 1, 0)` and a column tile at
`(N + 1, 1)`) is contained in a producible state of `T_N`. -/
theorem exists_prefix_state :
    ∃ τ : (system.{u} N).State, (system.{u} N).Producible τ ∧
      τ.1 Position.origin = some (seedTile.{u} N) ∧
      (∀ k < N, τ.1 (armPos k) = some (armTile.{u} N k)) ∧
      τ.1 (cornerPos N) = some (cornerTile.{u} N) ∧
      τ.1 (columnPos N) = some (columnTile.{u} N) := by
  have hparent : (system.{u} N).seedState.1 Position.origin = some (seedTile.{u} N) := by
    rw [seedState_val]
    exact System.SingletonRoot.raw_root _ _
  have hchain : PositiveLabeledPath (system.{u} N).glue.interactionLaw
      (Position.origin, seedTile.{u} N) (prefixTail.{u} N) := by
    refine chain_from N N 0 (by omega) _ ?_ rfl
    funext i
    fin_cases i <;> rfl
  have hvacant : ∀ node ∈ prefixTail.{u} N,
      Configuration.Vacant (system.{u} N).seedState.1 node.1 := by
    intro node hnode
    rw [seedState_val]
    exact System.SingletonRoot.raw_of_ne _ (prefixTail_ne_origin N node hnode)
  obtain ⟨finish, hprod, hplaced, hoff⟩ :=
    System.replayPositivePath (system.{u} N) rfl (system.{u} N).seedState
      (Position.origin, seedTile.{u} N) (prefixTail.{u} N) hparent hchain
      (prefixTail_nodup N) (prefixTail_inventory N) hvacant
  refine ⟨finish, System.FiniteProduces.toProduces _ hprod, ?_, ?_, ?_, ?_⟩
  · rw [hoff Position.origin ?_]
    · exact hparent
    · intro hmem
      obtain ⟨node, hnode, heq⟩ := List.mem_map.mp hmem
      exact prefixTail_ne_origin N node hnode heq
  · intro k hk
    exact hplaced (armNode N k) (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩))
  · exact hplaced (cornerPos N, cornerTile.{u} N) (List.mem_append_right _ (by simp))
  · exact hplaced (columnPos N, columnTile.{u} N) (List.mem_append_right _ (by simp))

/-! ## 3. The `N + 3` prefix tiles are pairwise distinct -/

/-- Index of the prefix: `none` the seed, `some k` the arm tile `h_k`, `false` the corner,
`true` the column tile. -/
abbrev PrefixIndex := Option (Fin N) ⊕ Bool

/-- Position of a prefix tile. -/
def prefixPos : PrefixIndex N → Pos
  | .inl none => Position.origin
  | .inl (some k) => armPos k
  | .inr false => cornerPos N
  | .inr true => columnPos N

/-- Tile type of a prefix tile. -/
def prefixVal : PrefixIndex N → TileType 2 (GluePort (Label.{u} N))
  | .inl none => seedTile N
  | .inl (some k) => armTile N k
  | .inr false => cornerTile N
  | .inr true => columnTile N

theorem card_prefixIndex : Fintype.card (PrefixIndex N) = N + 3 := by
  simp [PrefixIndex, Fintype.card_sum, Fintype.card_option]

theorem glue_inj {a b : ℕ} (ha : a < N + 2) (hb : b < N + 2)
    (h : glue.{u} N a = glue.{u} N b) : a = b := by
  have h' := congrArg (fun x => x.down.val) h
  simp only [glue, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

theorem prefixVal_injective : Function.Injective (prefixVal.{u} N) := by
  intro i j h
  have hw := congrFun h west
  have he := congrFun h east
  rcases i with (_ | k) | (_ | _) <;> rcases j with (_ | k') | (_ | _) <;>
    simp only [prefixVal, seedTile, armTile, cornerTile, columnTile, mkTile,
      west, east] at hw he <;>
    simp at hw he ⊢
  all_goals first
    | done
    | (have := glue_inj N (by omega) (by omega) hw; exact Fin.ext this)

end FlippedL

/-! ## 4. THEOREM N-LARGE -/

/-- **THEOREM N-LARGE.**  If `S` simulates `T_N` in the node's tile-type-level sense at block
size `m`, then `N + 3 ≤ |S.tileSet| ^ (m^2)`. -/
theorem n_large {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hEP : Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    N + 3 ≤ S.tileSet.card ^ ((m : ℕ) ^ 2) := by
  obtain ⟨τ, hτ, h0, harm, hc, hcol⟩ := FlippedL.exists_prefix_state.{u} N
  obtain ⟨α, _, hrep⟩ := hEP.image_complete hτ
  have hdec : ∀ i, R.decode (extract m α.1 (FlippedL.prefixPos N i)) =
      some (FlippedL.prefixVal.{u} N i) := by
    intro i
    have hi := congrFun hrep (FlippedL.prefixPos N i)
    rw [Representation.represented_apply, SliceEmbedding.sameDimension_embed] at hi
    rw [hi]
    rcases i with (_ | k) | (_ | _)
    · exact h0
    · exact harm k k.isLt
    · exact hc
    · exact hcol
  have hbound := card_le_of_distinct_decodes S m R α (FlippedL.prefixPos N)
    (FlippedL.prefixVal.{u} N) (FlippedL.prefixVal_injective N) hdec
    (by rw [FlippedL.card_prefixIndex]; omega)
  rwa [FlippedL.card_prefixIndex] at hbound

/-! ## 5. Corollaries for the Section 6 node -/

/-- The conclusion of `MW17.section6_blocker` holds whenever `|S.tileSet| ^ (m^2) < N + 3`:
there the simulation hypothesis is inconsistent by N-LARGE.  Temperature one and the node's
lower bound on `N` are not needed. -/
theorem section6_blocker_of_card_pow_lt {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (hsmall : S.tileSet.card ^ ((m : ℕ) ^ 2) < N + 3) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 :=
  absurd (n_large S N m R hEP) (Nat.not_le.mpr hsmall)

/-- `MW17.section6_blocker` with its exact hypotheses at block size `m = 1`: since
`20 * (|S.tileSet| + 1) ≤ N` gives `|S.tileSet| ^ 1 < N + 3`, the hypotheses are inconsistent. -/
theorem section6_blocker_m_one {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (_htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (R : Tile.Blocks.Representation 2 2 1 (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight 1) ∧
      ∀ P : List (PTile Label), HSuccessful S 1 P → ConflictsWith P α.1 := by
  refine section6_blocker_of_card_pow_lt S N 1 R hEP ?_
  simp only [PNat.one_coe, one_pow, pow_one]
  omega

end MW17

#print axioms MW17.card_le_of_distinct_decodes
#print axioms MW17.FlippedL.exists_prefix_state
#print axioms MW17.FlippedL.prefixVal_injective
#print axioms MW17.n_large
#print axioms MW17.section6_blocker_of_card_pow_lt
#print axioms MW17.section6_blocker_m_one
