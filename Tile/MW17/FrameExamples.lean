/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Frame

/-!
# MW17: non-vacuity of the replay-frame comparisons (FL3 (2)–(4), C1, FL4)

Companion of `Tile.MW17.Frame` (batch 1, lane F audit).  `Tile.MW17.Frame` already realizes
GB1, GB3, INV, FL1, FL2, FL3 (1), C2.conn and C3.eq.  This file realizes the remaining frame
statements on concrete temperature-one systems, every hypothesis proved for the concrete data:

* **FL3 (2) omission, (3) opposite sign, (4) same sign** — on the planar two-type witness
  `FrameExample.sys` at column `c = 0`, one active stage each, with a last-contact splice
  whose prefix respectively omits `g*`, contains it reversed, and contains it as in `P`.
* **C1** `oppositeSigns_earlier` — on the opposite-sign configuration of FL3 (3): every
  premise holds, so an earlier compatible h-successful path exists; consequently INV's
  predecessor premise (the extra premise of `oppositeSigns_incompatible`) is **false** there.
  That premise is the one C1 refutes by design and is the only one left out.
* **FL4** `recordedGamma_route_or_bridge` — on a five-tile directed system `RouteExample.dsys`
  whose h-successful paths at `h = 2` are classified (exactly two: `pathPD` and `pathQD`).
  All premises hold, including INV's predecessor premise, which is not vacuous: `pathQD`
  is a genuine ORD2 predecessor of `pathPD` (smaller rank at the first node) and conflicts
  with the history configuration.

## Declarations

* `Tile.MW17.FrameExample.fl3_omission_example` — FL3 (2).
* `Tile.MW17.FrameExample.fl3_opposite_example` — FL3 (3).
* `Tile.MW17.FrameExample.fl3_sameSign_example` — FL3 (4) (equal typed post-`ℓ` suffixes).
* `Tile.MW17.FrameExample.c1_opposite_example` — C1, and `¬hpred` on the same configuration.
* `Tile.MW17.RouteExample.hsuccD` — classification of the h-successful paths of `dsys`.
* `Tile.MW17.RouteExample.predD`, `Tile.MW17.RouteExample.inv_predecessor_example` — INV's
  predecessor premise, with an actual conflicting predecessor.
* `Tile.MW17.RouteExample.fl4_example` — FL4 (route, `Γ`-bridge, orientation).
-/

namespace Tile
namespace MW17

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Paths.TypedWord

/-! ## Generic helpers -/

section Helpers

variable {L : Type*} [DecidableEq L]

/-- The lowest `ℓ`-edge index is `k` when `k` is an `ℓ`-edge and every `ℓ`-edge not above
it is `k` itself. -/
theorem glueIdx_eq_of {PortState : Type*} {law : Model.InteractionLaw PortState} {c : ℤ}
    {X : TypedPath 2 law} {k : ℕ} (hk : GlueAt c X k)
    (huniq : ∀ j, GlueAt c X j → (nodeAt X j).1 1 ≤ (nodeAt X k).1 1 → j = k) :
    glueIdx c X = k := by
  obtain ⟨hg, hmin⟩ := glueIdx_spec (⟨k, hk⟩ : Crosses c X)
  exact huniq _ hg (hmin k hk)

/-- A one-stage history: stage `r` is `R0` exactly when `r = 0`. -/
theorem single_ref {S : System 2 L} {R0 R : Reference S} {r : ℕ}
    (h : [some R0][r]? = some (some R)) : r = 0 ∧ R = R0 := by
  rcases r with _ | r
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp at h

/-- A one-stage history replaying a seed-avoiding reference retains the whole reference. -/
theorem retained_single {S : System 2 L} {R : Reference S}
    (hvac : ∀ n ∈ R.path.nodes, S.seed n.1 = none) :
    retainedAt S [some R] 0 = R.path.nodes := by
  rw [retainedAt_of_getElem? (R := R) rfl, historyState_zero]
  apply compatiblePrefix_eq_self
  intro n hn t ht
  rw [hvac n hn] at ht
  cases ht

/-- A path avoiding the seed and containing every retained node (as typed nodes) is
compatible with every history state. -/
theorem historyState_compatible_of_subset {S : System 2 L}
    {refs : List (Option (Reference S))} {s : ℕ} {X : TypedPath 2 S.glue.interactionLaw}
    (hseed : ∀ n ∈ X.nodes, S.seed n.1 = none)
    (hsub : ∀ r < s, ∀ n ∈ retainedAt S refs r, n ∈ X.nodes) :
    Configuration.Compatible (historyState S refs s) (asm X.nodes) := by
  intro p x y hx hy
  have hy' := mem_of_asm_eq_some hy
  rcases historyState_value_cases refs s hx with h | ⟨r, hr, hm⟩
  · have h0 : S.seed p = none := hseed _ hy'
    rw [h0] at h; cases h
  · have h1 : asm X.nodes p = some x := asm_of_mem X.nodup (hsub r hr _ hm)
    rw [h1] at hy
    exact Option.some.inj hy

/-- Repackaging an opposite-edge witness through an equation for the retained prefix. -/
theorem retained_edge_of {S : System 2 L} {refs : List (Option (Reference S))} {r : ℕ}
    {l : List (Node 2 (GluePort L))} (hl : retainedAt S refs r = l)
    {e : Position 2 × Position 2} (hk : 1 < l.length)
    (he : ((l[0]'(by omega)).1, (l[1]'hk).1) = e) :
    ∃ k, ∃ hk : k + 1 < (retainedAt S refs r).length,
      (((retainedAt S refs r)[k]'(by omega)).1, ((retainedAt S refs r)[k + 1]).1) = e := by
  subst hl
  exact ⟨0, hk, he⟩

end Helpers

namespace FrameExample

theorem seedLeft : ∀ x t, sys.seed x = some t → x 0 ≤ 0 := by
  intro x t hx
  have hx0 : x = q (x 0) (x 1) := by funext j; fin_cases j <;> rfl
  rw [hx0, seed_q] at hx
  split_ifs at hx with h0
  · omega

/-! ## The current original `P` of FL3 (2)/(3) and C1 -/

/-- `P = (1,0), (1,1), (0,1), (0,2), (1,2), (1,3)`: east of the seed, north, **west** across
`ℓ` at row `1` (its lowest `ℓ`-edge), north, east across `ℓ` at row `2`, north to `h = 3`. -/
def pathPA : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 1 0, q 1 1, q 0 1, q 0 2, q 1 2, q 1 3] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using north 1 0)
      (List.IsChain.cons_cons (by simpa using west 0 1)
        (List.IsChain.cons_cons (by simpa using north 0 1)
          (List.IsChain.cons_cons (by simpa using east 0 2)
            (List.IsChain.cons_cons (by simpa using north 1 2) (List.isChain_singleton _))))))

theorem pathPA_anchored : SeedAnchored sys seedNode pathPA where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, pathPA, fullPath, TypedPath.head] using east 0 0
  inventory := by
    intro n hn; simp [pathPA, fullPath] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sys]
  vacant := by
    intro n hn; simp [pathPA, fullPath] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> exact vacant_of (by simp)

theorem pathPA_hsucc : HSucc sys 3 pathPA :=
  ⟨⟨seedNode, pathPA_anchored⟩, by simp [TypedPath.last, pathPA, fullPath], by
    intro n hn; simp [pathPA, fullPath] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp⟩

theorem pathPA_glue1 : GlueAt 0 pathPA 1 := by
  refine ⟨by simp [pathPA, fullPath], ?_⟩
  rw [nodeAt_eq pathPA (by simp [pathPA, fullPath]), nodeAt_eq pathPA (by simp [pathPA, fullPath])]
  simp [pathPA, fullPath, HorizontalAt]

theorem pathPA_crosses : Crosses 0 pathPA := ⟨1, pathPA_glue1⟩

theorem pathPA_glueIdx : glueIdx 0 pathPA = 1 := by
  refine glueIdx_eq_of pathPA_glue1 ?_
  intro j hj hle
  obtain ⟨hk, hH⟩ := hj
  simp only [pathPA, fullPath, List.length_map, List.length_cons, List.length_nil] at hk
  rcases j with _ | _ | _ | _ | _ | j
  · exfalso
    rw [nodeAt_eq pathPA (by simp [pathPA, fullPath]),
      nodeAt_eq pathPA (by simp [pathPA, fullPath])] at hH
    simp [pathPA, fullPath, HorizontalAt] at hH
  · rfl
  · exfalso
    rw [nodeAt_eq pathPA (by simp [pathPA, fullPath]),
      nodeAt_eq pathPA (by simp [pathPA, fullPath])] at hH
    simp [pathPA, fullPath, HorizontalAt] at hH
  · exfalso
    rw [nodeAt_eq pathPA (by simp [pathPA, fullPath]),
      nodeAt_eq pathPA (by simp [pathPA, fullPath])] at hle
    simp [pathPA, fullPath] at hle
  · exfalso
    rw [nodeAt_eq pathPA (by simp [pathPA, fullPath]),
      nodeAt_eq pathPA (by simp [pathPA, fullPath])] at hH
    simp [pathPA, fullPath, HorizontalAt] at hH
  · omega

theorem pathPA_glueRow : glueRow 0 pathPA = 1 := by
  unfold glueRow
  rw [pathPA_glueIdx, nodeAt_eq pathPA (by simp [pathPA, fullPath])]
  simp [pathPA, fullPath]

theorem pathPA_eastKey : eastKey 0 pathPA = 1 := by
  unfold eastKey
  rw [pathPA_glueIdx, nodeAt_eq pathPA (by simp [pathPA, fullPath]),
    nodeAt_eq pathPA (by simp [pathPA, fullPath])]
  simp [pathPA, fullPath]

theorem pathPA_last : 0 < pathPA.last.1 0 := by simp [TypedPath.last, pathPA, fullPath]

/-- `g* = ((1,1), (0,1))`, traversed westward by `P`. -/
theorem pathPA_lowestEdge : lowestEdge 0 pathPA = (q 1 1, q 0 1) := by
  unfold lowestEdge
  rw [pathPA_glueIdx]
  rfl

/-! ## FL3 (3) and C1: the opposite-sign configuration -/

/-- The reference `E = (0,1), (1,1), (1,2)` (below `h = 3`): it crosses `ℓ` **east** at row
`1`, i.e. it holds `g*` reversed. -/
def pathFA : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 0 1, q 1 1, q 1 2] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using east 0 1)
      (List.IsChain.cons_cons (by simpa using north 1 1) (List.isChain_singleton _)))

theorem pathFA_anchored : SeedAnchored sys seedNode pathFA where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, pathFA, fullPath, TypedPath.head] using north 0 0
  inventory := by
    intro n hn; simp [pathFA, fullPath] at hn
    rcases hn with rfl | rfl | rfl <;> simp [sys]
  vacant := by
    intro n hn; simp [pathFA, fullPath] at hn
    rcases hn with rfl | rfl | rfl <;> exact vacant_of (by simp)

/-- Its original `O = (0,1), (1,1), (1,2), (1,3)`: h-successful at `h = 3`, lowest
`ℓ`-edge `((0,1), (1,1))` east at row `1`. -/
def pathOA : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 0 1, q 1 1, q 1 2, q 1 3] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using east 0 1)
      (List.IsChain.cons_cons (by simpa using north 1 1)
        (List.IsChain.cons_cons (by simpa using north 1 2) (List.isChain_singleton _))))

theorem pathOA_glue0 : GlueAt 0 pathOA 0 := by
  refine ⟨by simp [pathOA, fullPath], ?_⟩
  rw [nodeAt_eq pathOA (by simp [pathOA, fullPath]), nodeAt_eq pathOA (by simp [pathOA, fullPath])]
  simp [pathOA, fullPath, HorizontalAt]

theorem pathOA_crosses : Crosses 0 pathOA := ⟨0, pathOA_glue0⟩

theorem pathOA_glueIdx : glueIdx 0 pathOA = 0 := by
  refine glueIdx_eq_of pathOA_glue0 ?_
  intro j hj _
  obtain ⟨hk, hH⟩ := hj
  simp only [pathOA, fullPath, List.length_map, List.length_cons, List.length_nil] at hk
  rcases j with _ | _ | _ | j
  · rfl
  all_goals exfalso
  all_goals first
    | omega
    | (rw [nodeAt_eq pathOA (by simp [pathOA, fullPath]),
          nodeAt_eq pathOA (by simp [pathOA, fullPath])] at hH
       simp [pathOA, fullPath, HorizontalAt] at hH)

theorem pathOA_glueRow : glueRow 0 pathOA = 1 := by
  unfold glueRow
  rw [pathOA_glueIdx, nodeAt_eq pathOA (by simp [pathOA, fullPath])]
  simp [pathOA, fullPath]

theorem pathOA_eastKey : eastKey 0 pathOA = 0 := by
  unfold eastKey
  rw [pathOA_glueIdx, nodeAt_eq pathOA (by simp [pathOA, fullPath]),
    nodeAt_eq pathOA (by simp [pathOA, fullPath])]
  simp [pathOA, fullPath]

/-- The one-stage history replaying `E = pathFA`. -/
abbrev refsA : List (Option (Reference sys)) := [some ⟨seedNode, pathFA⟩]

theorem retainedA : retainedAt sys refsA 0 = pathFA.nodes :=
  retained_single fun n hn => pathFA_anchored.vacant n hn

theorem refsA_valid : ∀ R, some R ∈ refsA → R.Valid sys 3 := by
  intro R hR
  simp only [refsA, List.mem_singleton, Option.some.injEq] at hR
  subst hR
  refine ⟨pathFA_anchored, ?_⟩
  intro n hn; simp [pathFA, fullPath] at hn
  rcases hn with rfl | rfl | rfl <;> simp

theorem A_anchor : ∀ (r : ℕ) (R : Reference sys), refsA[r]? = some (some R) →
    R.parent.1 0 ≤ 0 ∧ R.path.head.1 0 ≤ 0 := by
  intro r R hR
  obtain ⟨-, rfl⟩ := single_ref hR
  exact ⟨by simp [seedNode], by simp [pathFA, fullPath, TypedPath.head]⟩

theorem A_order (Rk : TileRank (GluePort Unit))
    (code : TypedPath 2 sys.glue.interactionLaw → ℕ) :
    ∀ (r : ℕ) (R : Reference sys), refsA[r]? = some (some R) →
      SuccessfulOrder 0 Rk code ((fun _ => pathOA) r) pathPA ∨ (fun _ => pathOA) r = pathPA :=
  fun _ _ _ => Or.inl (successfulOrder_of_sign pathOA_crosses pathPA_crosses
    (by rw [pathOA_glueRow, pathPA_glueRow]) pathOA_eastKey pathPA_eastKey)

theorem A_low : ∀ (r : ℕ) (R : Reference sys), refsA[r]? = some (some R) →
    ∀ k, GlueAt 0 R.path k → glueRow 0 ((fun _ => pathOA) r) ≤ (posAt R.path k) 1 := by
  intro r R hR k hk
  obtain ⟨-, rfl⟩ := single_ref hR
  obtain ⟨hk, -⟩ := hk
  change glueRow 0 pathOA ≤ (posAt pathFA k) 1
  rw [pathOA_glueRow]
  simp only [pathFA, fullPath, List.length_map, List.length_cons, List.length_nil] at hk
  rcases k with _ | _ | k
  · rw [posAt_eq pathFA (by simp [pathFA, fullPath])]; simp [pathFA, fullPath]
  · rw [posAt_eq pathFA (by simp [pathFA, fullPath])]; simp [pathFA, fullPath]
  · omega

theorem A_pres : ∀ (r : ℕ) (R : Reference sys), refsA[r]? = some (some R) →
    ∃ k, k + 1 < R.path.nodes.length ∧
      posAt R.path k = posAt ((fun _ => pathOA) r) (glueIdx 0 ((fun _ => pathOA) r)) ∧
      posAt R.path (k + 1) = posAt ((fun _ => pathOA) r) (glueIdx 0 ((fun _ => pathOA) r) + 1) := by
  intro r R hR
  obtain ⟨-, rfl⟩ := single_ref hR
  refine ⟨0, by simp [pathFA, fullPath], ?_, ?_⟩
  · show posAt pathFA 0 = posAt pathOA (glueIdx 0 pathOA)
    rw [pathOA_glueIdx]; rfl
  · show posAt pathFA (0 + 1) = posAt pathOA (glueIdx 0 pathOA + 1)
    rw [pathOA_glueIdx]; rfl

/-- `P` is compatible with the history configuration `σ ∪ E`. -/
theorem A_compat : Configuration.Compatible (historyState sys refsA 1) (asm pathPA.nodes) := by
  refine historyState_compatible_of_subset (fun n hn => pathPA_anchored.vacant n hn) ?_
  intro r hr n hn
  have hr0 : r = 0 := by omega
  subst hr0
  rw [retainedA] at hn
  simp [pathFA, fullPath] at hn
  rcases hn with rfl | rfl | rfl <;> simp [pathPA, fullPath]

/-- **FL3 (3) is non-vacuous** (opposite sign).  In the history replaying `E = pathFA`
(original `O = pathOA`, east across `ℓ` at row `1`, processed before `P` by east-before-west),
the current original `P = pathPA` crosses `ℓ` **west** at its lowest edge `g* = ((1,1),(0,1))`.
The last contact of `P` with `F = E` is `P[4] = F[2] = (1,2)` (`b = 4`, `a = 2`), and
`F[0..2]` contains `g*` reversed at `k = 0`.  All FL3 hypotheses are proved; FL3 (3) gives
`b ≥ p + 1`, `P` west and the splice `Q = F[0..2] ++ P[5..] = pathOA` earlier than `P`. -/
theorem fl3_opposite_example (Rk : TileRank (GluePort Unit))
    (code : TypedPath 2 sys.glue.interactionLaw → ℕ) :
    glueIdx 0 pathPA + 1 ≤ 4 ∧ eastKey 0 pathPA = 1 ∧
      SuccessfulOrder 0 Rk code pathOA pathPA := by
  obtain ⟨-, hcmp⟩ := recordedGamma_crossings sys 0 Rk code refsA (fun _ => pathOA) pathPA
    pathPA_crosses seedLeft A_anchor (fun _ _ _ => pathOA_crosses) (A_order Rk code) A_low A_pres
  obtain ⟨-, h3, -⟩ := hcmp 0 ⟨seedNode, pathFA⟩ rfl pathFA pathOA retainedA.symm 2 4
    (by simp [pathFA, fullPath]) (by simp [pathPA, fullPath]) (by simp [pathFA, pathPA, fullPath])
    (by
      intro k hk hbk hmem
      have hk5 : k = 5 := by simp [pathPA, fullPath] at hk; omega
      subst hk5
      simp [pathPA, fullPath, pathFA, positions] at hmem)
    rfl pathPA_last
  exact h3 ⟨0, by omega, by rw [pathPA_lowestEdge]; rfl⟩

/-- **C1 is non-vacuous** (`oppositeSigns_earlier`).  The opposite-sign configuration of
FL3 (3) satisfies every premise of C1: `P = pathPA` h-successful at `h = 3`, crossing `ℓ`
(`c = 0`) and ending right of it, compatible with the final history configuration; the valid
reference `E = pathFA` with seed and anchor left of `ℓ`; its original `pathOA` crossing,
processed before `P`, with no lower `E`-crossing and preserved lowest edge; and the retained
`F = E` holds `g*` reversed.  C1 then gives an earlier compatible h-successful path.

The companion `oppositeSigns_incompatible` takes all of these premises **and** INV's
predecessor premise `hpred` (every ORD2-predecessor of `P` conflicts with `α`).  `hpred` is the
single premise not realized here, by design: C1's conclusion refutes it, which the second
conjunct derives from `oppositeSigns_incompatible` itself.  Every other premise of
`oppositeSigns_incompatible` is the one proved here. -/
theorem c1_opposite_example (Rk : TileRank (GluePort Unit))
    (code : TypedPath 2 sys.glue.interactionLaw → ℕ) :
    (∃ Q : TypedPath 2 sys.glue.interactionLaw, HSucc sys 3 Q ∧
      Configuration.Compatible (historyState sys refsA 1) (asm Q.nodes) ∧
      SuccessfulOrder 0 Rk code Q pathPA) ∧
    ¬(∀ Q, HSucc sys 3 Q → SuccessfulOrder 0 Rk code Q pathPA →
      Conflict (historyState sys refsA 1) Q.nodes) := by
  have hopp := retained_edge_of retainedA (by simp [pathFA, fullPath])
    (e := (lowestEdge 0 pathPA).swap) (by rw [pathPA_lowestEdge]; rfl)
  refine ⟨oppositeSigns_earlier sys sys_temp 3 0 Rk code refsA (fun _ => pathOA) pathPA
    refsA_valid pathPA_hsucc pathPA_crosses pathPA_last seedLeft A_anchor
    (fun _ _ _ => pathOA_crosses) (A_order Rk code) A_low A_pres A_compat 0 _ rfl hopp,
    fun hpred => oppositeSigns_incompatible sys sys_temp 3 0 Rk code refsA (fun _ => pathOA)
      pathPA refsA_valid pathPA_hsucc pathPA_crosses pathPA_last seedLeft A_anchor
      (fun _ _ _ => pathOA_crosses) (A_order Rk code) A_low A_pres A_compat hpred 0 _ rfl hopp⟩

/-! ## FL3 (2): omission -/

/-- The reference `E = (0,1), (0,2), (1,2)` (below `h = 3`): north of the seed, then east
across `ℓ` at row `2`; it never uses `g*`. -/
def pathFB : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 0 1, q 0 2, q 1 2] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using north 0 1)
      (List.IsChain.cons_cons (by simpa using east 0 2) (List.isChain_singleton _)))

theorem pathFB_anchored : SeedAnchored sys seedNode pathFB where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, pathFB, fullPath, TypedPath.head] using north 0 0
  inventory := by
    intro n hn; simp [pathFB, fullPath] at hn
    rcases hn with rfl | rfl | rfl <;> simp [sys]
  vacant := by
    intro n hn; simp [pathFB, fullPath] at hn
    rcases hn with rfl | rfl | rfl <;> exact vacant_of (by simp)

/-- Its original `O = (0,1), (0,2), (1,2), (1,3)`: h-successful at `h = 3`, lowest `ℓ`-edge
at row `2`, hence processed before `P` (higher lowest crossing). -/
def pathOB : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 0 1, q 0 2, q 1 2, q 1 3] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using north 0 1)
      (List.IsChain.cons_cons (by simpa using east 0 2)
        (List.IsChain.cons_cons (by simpa using north 1 2) (List.isChain_singleton _))))

theorem pathOB_glue1 : GlueAt 0 pathOB 1 := by
  refine ⟨by simp [pathOB, fullPath], ?_⟩
  rw [nodeAt_eq pathOB (by simp [pathOB, fullPath]), nodeAt_eq pathOB (by simp [pathOB, fullPath])]
  simp [pathOB, fullPath, HorizontalAt]

theorem pathOB_crosses : Crosses 0 pathOB := ⟨1, pathOB_glue1⟩

theorem pathOB_glueIdx : glueIdx 0 pathOB = 1 := by
  refine glueIdx_eq_of pathOB_glue1 ?_
  intro j hj _
  obtain ⟨hk, hH⟩ := hj
  simp only [pathOB, fullPath, List.length_map, List.length_cons, List.length_nil] at hk
  rcases j with _ | _ | _ | j
  · exfalso
    rw [nodeAt_eq pathOB (by simp [pathOB, fullPath]),
      nodeAt_eq pathOB (by simp [pathOB, fullPath])] at hH
    simp [pathOB, fullPath, HorizontalAt] at hH
  · rfl
  all_goals exfalso
  all_goals first
    | omega
    | (rw [nodeAt_eq pathOB (by simp [pathOB, fullPath]),
          nodeAt_eq pathOB (by simp [pathOB, fullPath])] at hH
       simp [pathOB, fullPath, HorizontalAt] at hH)

theorem pathOB_glueRow : glueRow 0 pathOB = 2 := by
  unfold glueRow
  rw [pathOB_glueIdx, nodeAt_eq pathOB (by simp [pathOB, fullPath])]
  simp [pathOB, fullPath]

/-- The one-stage history replaying `E = pathFB`. -/
abbrev refsB : List (Option (Reference sys)) := [some ⟨seedNode, pathFB⟩]

theorem retainedB : retainedAt sys refsB 0 = pathFB.nodes :=
  retained_single fun n hn => pathFB_anchored.vacant n hn

/-- **FL3 (2) is non-vacuous** (omission).  In the history replaying `E = pathFB` (original
`O = pathOB`, lowest crossing at row `2` above `P`'s row `1`, so `O ≺ P`), the current
original `P = pathPA` has last contact `P[4] = F[2] = (1,2)` with `F = E` (`b = 4 ≥ p + 1 = 2`,
`a = 2`), and `F[0..2]` omits `g* = ((1,1),(0,1))` in both orientations although it has an
`ℓ`-edge of its own (at row `2`).  All FL3 hypotheses are proved; FL3 (2) gives the splice
`Q = F[0..2] ++ P[5..] = pathOB` earlier than `P`. -/
theorem fl3_omission_example (Rk : TileRank (GluePort Unit))
    (code : TypedPath 2 sys.glue.interactionLaw → ℕ) :
    SuccessfulOrder 0 Rk code pathOB pathPA := by
  obtain ⟨-, hcmp⟩ := recordedGamma_crossings sys 0 Rk code refsB (fun _ => pathOB) pathPA
    pathPA_crosses seedLeft
    (by
      intro r R hR
      obtain ⟨-, rfl⟩ := single_ref hR
      exact ⟨by simp [seedNode], by simp [pathFB, fullPath, TypedPath.head]⟩)
    (fun _ _ _ => pathOB_crosses)
    (fun _ _ _ => Or.inl (successfulOrder_of_rowLt pathOB_crosses pathPA_crosses
      (by rw [pathOB_glueRow, pathPA_glueRow]; norm_num)))
    (by
      intro r R hR k hk
      obtain ⟨-, rfl⟩ := single_ref hR
      obtain ⟨hk, hH⟩ := hk
      change glueRow 0 pathOB ≤ (posAt pathFB k) 1
      rw [pathOB_glueRow]
      simp only [pathFB, fullPath, List.length_map, List.length_cons, List.length_nil] at hk
      rcases k with _ | _ | k
      · exfalso
        rw [nodeAt_eq pathFB (by simp [pathFB, fullPath]),
          nodeAt_eq pathFB (by simp [pathFB, fullPath])] at hH
        simp [pathFB, fullPath, HorizontalAt] at hH
      · rw [posAt_eq pathFB (by simp [pathFB, fullPath])]; simp [pathFB, fullPath]
      · omega)
    (by
      intro r R hR
      obtain ⟨-, rfl⟩ := single_ref hR
      refine ⟨1, by simp [pathFB, fullPath], ?_, ?_⟩
      · show posAt pathFB 1 = posAt pathOB (glueIdx 0 pathOB)
        rw [pathOB_glueIdx]; rfl
      · show posAt pathFB (1 + 1) = posAt pathOB (glueIdx 0 pathOB + 1)
        rw [pathOB_glueIdx]; rfl)
  obtain ⟨h2, -, -⟩ := hcmp 0 ⟨seedNode, pathFB⟩ rfl pathFB pathOB retainedB.symm 2 4
    (by simp [pathFB, fullPath]) (by simp [pathPA, fullPath]) (by simp [pathFB, pathPA, fullPath])
    (by
      intro k hk hbk hmem
      have hk5 : k = 5 := by simp [pathPA, fullPath] at hk; omega
      subst hk5
      simp [pathPA, fullPath, pathFB, positions] at hmem)
    rfl pathPA_last
  refine h2 (by rw [pathPA_glueIdx]; omega) ?_
  intro k hk
  rw [pathPA_lowestEdge]
  rcases k with _ | _ | k
  · show ¬((q 0 1, q 0 2) = (q 1 1, q 0 1) ∨ (q 0 1, q 0 2) = (q 1 1, q 0 1).swap)
    simp
  · show ¬((q 0 2, q 1 2) = (q 1 1, q 0 1) ∨ (q 0 2, q 1 2) = (q 1 1, q 0 1).swap)
    simp
  · omega

/-! ## FL3 (4): same sign -/

/-- The reference `E = (0,-1), (1,-1)` (below `h = 1`): south of the seed, then east across
`ℓ` at row `-1`. -/
def pathFC : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 0 (-1), q 1 (-1)] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using east 0 (-1)) (List.isChain_singleton _))

theorem pathFC_anchored : SeedAnchored sys seedNode pathFC where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, pathFC, fullPath, TypedPath.head] using south 0 (-1)
  inventory := by
    intro n hn; simp [pathFC, fullPath] at hn
    rcases hn with rfl | rfl <;> simp [sys]
  vacant := by
    intro n hn; simp [pathFC, fullPath] at hn
    rcases hn with rfl | rfl <;> exact vacant_of (by simp)

/-- The current original (and the original of the stage) `P = (-1,0), (-1,-1), (0,-1),
(1,-1), (1,0), (1,1)`: west of the seed, south, east across `x = -1 | 0`, east across `ℓ` at
row `-1` (its only `ℓ`-edge), north to `h = 1`. -/
def pathPC : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q (-1) 0, q (-1) (-1), q 0 (-1), q 1 (-1), q 1 0, q 1 1] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using south (-1) (-1))
      (List.IsChain.cons_cons (by simpa using east (-1) (-1))
        (List.IsChain.cons_cons (by simpa using east 0 (-1))
          (List.IsChain.cons_cons (by simpa using north 1 (-1))
            (List.IsChain.cons_cons (by simpa using north 1 0) (List.isChain_singleton _))))))

theorem pathPC_glue2 : GlueAt 0 pathPC 2 := by
  refine ⟨by simp [pathPC, fullPath], ?_⟩
  rw [nodeAt_eq pathPC (by simp [pathPC, fullPath]), nodeAt_eq pathPC (by simp [pathPC, fullPath])]
  simp [pathPC, fullPath, HorizontalAt]

theorem pathPC_crosses : Crosses 0 pathPC := ⟨2, pathPC_glue2⟩

theorem pathPC_glueIdx : glueIdx 0 pathPC = 2 := by
  refine glueIdx_eq_of pathPC_glue2 ?_
  intro j hj _
  obtain ⟨hk, hH⟩ := hj
  simp only [pathPC, fullPath, List.length_map, List.length_cons, List.length_nil] at hk
  rcases j with _ | _ | _ | j
  · exfalso
    rw [nodeAt_eq pathPC (by simp [pathPC, fullPath]),
      nodeAt_eq pathPC (by simp [pathPC, fullPath])] at hH
    simp [pathPC, fullPath, HorizontalAt] at hH
  · exfalso
    rw [nodeAt_eq pathPC (by simp [pathPC, fullPath]),
      nodeAt_eq pathPC (by simp [pathPC, fullPath])] at hH
    simp [pathPC, fullPath, HorizontalAt] at hH
  · rfl
  rcases j with _ | _ | _ | j
  all_goals exfalso
  all_goals first
    | omega
    | (rw [nodeAt_eq pathPC (by simp [pathPC, fullPath]),
          nodeAt_eq pathPC (by simp [pathPC, fullPath])] at hH
       simp [pathPC, fullPath, HorizontalAt] at hH)

theorem pathPC_glueRow : glueRow 0 pathPC = -1 := by
  unfold glueRow
  rw [pathPC_glueIdx, nodeAt_eq pathPC (by simp [pathPC, fullPath])]
  simp [pathPC, fullPath]

/-- The one-stage history replaying `E = pathFC`. -/
abbrev refsC : List (Option (Reference sys)) := [some ⟨seedNode, pathFC⟩]

theorem retainedC : retainedAt sys refsC 0 = pathFC.nodes :=
  retained_single fun n hn => pathFC_anchored.vacant n hn

/-- **FL3 (4) is non-vacuous** (same sign).  In the history replaying `E = pathFC` whose
original is `P = pathPC` itself (`Oʳ = P`), the last contact of `P` with `F = E` is
`P[3] = F[1] = (1,-1)` (`b = 3 = p + 1`, `a = 1`) and `F[0..1]` contains `g* = ((0,-1),(1,-1))`
in `P`'s direction.  All FL3 hypotheses are proved; FL3 (4) gives `b ≥ p + 1`, equal numeric
keys of the splice `Q = F[0..1] ++ P[4..] = pathC` and `P`, and `Q ≺ P` exactly by suffix
priority or code.  Here the post-`ℓ` suffixes are literally equal, so the comparison is decided
by the code alone. -/
theorem fl3_sameSign_example (Rk : TileRank (GluePort Unit))
    (code : TypedPath 2 sys.glue.interactionLaw → ℕ) :
    glueIdx 0 pathPC + 1 ≤ 3 ∧ KeyEq 0 pathC pathPC ∧
      (SuccessfulOrder 0 Rk code pathC pathPC ↔
        TypedPriority (glueSign 0 pathC) Rk (postSuffix 0 pathC) (postSuffix 0 pathPC) ∨
          (postSuffix 0 pathC = postSuffix 0 pathPC ∧ code pathC < code pathPC)) ∧
      postSuffix 0 pathC = postSuffix 0 pathPC := by
  obtain ⟨-, hcmp⟩ := recordedGamma_crossings sys 0 Rk code refsC (fun _ => pathPC) pathPC
    pathPC_crosses seedLeft
    (by
      intro r R hR
      obtain ⟨-, rfl⟩ := single_ref hR
      exact ⟨by simp [seedNode], by simp [pathFC, fullPath, TypedPath.head]⟩)
    (fun _ _ _ => pathPC_crosses) (fun _ _ _ => Or.inr rfl)
    (by
      intro r R hR k hk
      obtain ⟨-, rfl⟩ := single_ref hR
      obtain ⟨hk, -⟩ := hk
      change glueRow 0 pathPC ≤ (posAt pathFC k) 1
      rw [pathPC_glueRow]
      simp only [pathFC, fullPath, List.length_map, List.length_cons, List.length_nil] at hk
      rcases k with _ | k
      · rw [posAt_eq pathFC (by simp [pathFC, fullPath])]; simp [pathFC, fullPath]
      · omega)
    (by
      intro r R hR
      obtain ⟨-, rfl⟩ := single_ref hR
      refine ⟨0, by simp [pathFC, fullPath], ?_, ?_⟩
      · show posAt pathFC 0 = posAt pathPC (glueIdx 0 pathPC)
        rw [pathPC_glueIdx]; rfl
      · show posAt pathFC (0 + 1) = posAt pathPC (glueIdx 0 pathPC + 1)
        rw [pathPC_glueIdx]; rfl)
  obtain ⟨-, -, h4⟩ := hcmp 0 ⟨seedNode, pathFC⟩ rfl pathFC pathC retainedC.symm 1 3
    (by simp [pathFC, fullPath]) (by simp [pathPC, fullPath]) (by simp [pathFC, pathPC, fullPath])
    (by
      intro k hk hbk hmem
      simp only [pathPC, fullPath, List.length_map, List.length_cons, List.length_nil] at hk
      rcases k with _ | _ | _ | _ | _ | _ | k
      all_goals first
        | omega
        | simp [pathPC, fullPath, pathFC, positions] at hmem)
    rfl (by simp [TypedPath.last, pathPC, fullPath])
  obtain ⟨hb, hkey, hiff⟩ := h4 ⟨0, by omega, by
    unfold lowestEdge; rw [pathPC_glueIdx]; rfl⟩
  refine ⟨hb, hkey, hiff, ?_⟩
  rw [postSuffix_eq pathC_crosses, postSuffix_eq pathPC_crosses, pathC_glueIdx, pathPC_glueIdx]
  rfl

end FrameExample

/-! ## FL4 on a directed five-tile system -/

namespace RouteExample

open Witness.FlippedL (mkTile)
open FrameExample (q)

/-- The seed type: north glue `0`. -/
def tS : TileType 2 (GluePort ℕ) := mkTile (some 0) none none none
/-- The low-rank entry type: south glue `0`, east glue `1`. -/
def tA : TileType 2 (GluePort ℕ) := mkTile none (some 1) (some 0) none
/-- The competing entry type: as `tA`, plus a dangling north glue `3`. -/
def tA' : TileType 2 (GluePort ℕ) := mkTile (some 3) (some 1) (some 0) none
/-- West glue `1`, north glue `2`. -/
def tB : TileType 2 (GluePort ℕ) := mkTile (some 2) none none (some 1)
/-- South glue `2` only. -/
def tC : TileType 2 (GluePort ℕ) := mkTile none none (some 2) none

theorem tA_ne_tA' : tA ≠ tA' := fun h => by simpa [tA, tA', mkTile, north] using congrFun h north

/-- The directed witness: planar, temperature one, every glue of strength one, inventory
`{tS, tA, tA', tB, tC}`, singleton seed `tS` at the origin.  Its h-successful paths at `h = 2`
are exactly `tA@(0,1) tB@(1,1) tC@(1,2)` and `tA'@(0,1) tB@(1,1) tC@(1,2)` (`hsuccD`). -/
def dsys : System 2 ℕ where
  glue := ⟨fun _ => 1⟩
  tileSet := {tS, tA, tA', tB, tC}
  seed := System.SingletonRoot.raw 0 tS
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton 0
  seed_isAssembly := System.SingletonRoot.raw_isAssembly 0 tS
  seed_usesOnly := by
    intro p c hc
    by_cases hp : p = 0
    · subst hp
      rw [System.SingletonRoot.raw_root] at hc
      cases hc
      simp
    · rw [System.SingletonRoot.raw_of_ne tS hp] at hc
      cases hc
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ 0 tS)

theorem dsys_temp : dsys.TemperatureOne := rfl

theorem seedD_q (x y : ℤ) : dsys.seed (q x y) = if x = 0 ∧ y = 0 then some tS else none := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    have : q 0 0 = 0 := by funext j; fin_cases j <;> rfl
    rw [if_pos ⟨rfl, rfl⟩, this]
    exact System.SingletonRoot.raw_root 0 tS
  · rw [if_neg h]
    apply System.SingletonRoot.raw_of_ne
    intro h0
    apply h
    exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩

theorem seedD_cases {p : Position 2} {t : TileType 2 (GluePort ℕ)} (hp : dsys.seed p = some t) :
    p 0 = 0 ∧ p 1 = 0 := by
  have hp0 : p = q (p 0) (p 1) := by funext j; fin_cases j <;> rfl
  rw [hp0, seedD_q] at hp
  by_cases h0 : p 0 = 0 ∧ p 1 = 0
  · exact h0
  · rw [if_neg h0] at hp; cases hp

/-- The seed node. -/
def seedNodeD : Node 2 (GluePort ℕ) := (q 0 0, tS)

theorem seedNodeD_occupied : dsys.seedState.1 seedNodeD.1 = some seedNodeD.2 := by
  change dsys.seed (q 0 0) = some tS
  rw [seedD_q]; simp

theorem vacantD_of {x y : ℤ} (h : ¬(x = 0 ∧ y = 0)) :
    Configuration.Vacant dsys.seedState.1 (q x y) := by
  change dsys.seed (q x y) = none
  rw [seedD_q, if_neg h]

/-! ### The steps -/

theorem stepSA : PositiveRouteStep dsys.glue.interactionLaw (q 0 0, tS) (q 0 1, tA) :=
  ⟨⟨1, AxisSign.negative⟩, by
    funext j; fin_cases j <;> simp [Position.translate, Direction.step, AxisSign.coefficient],
    by decide⟩

theorem stepSA' : PositiveRouteStep dsys.glue.interactionLaw (q 0 0, tS) (q 0 1, tA') :=
  ⟨⟨1, AxisSign.negative⟩, by
    funext j; fin_cases j <;> simp [Position.translate, Direction.step, AxisSign.coefficient],
    by decide⟩

theorem stepAB : PositiveRouteStep dsys.glue.interactionLaw (q 0 1, tA) (q 1 1, tB) :=
  ⟨⟨0, AxisSign.negative⟩, by
    funext j; fin_cases j <;> simp [Position.translate, Direction.step, AxisSign.coefficient],
    by decide⟩

theorem stepA'B : PositiveRouteStep dsys.glue.interactionLaw (q 0 1, tA') (q 1 1, tB) :=
  ⟨⟨0, AxisSign.negative⟩, by
    funext j; fin_cases j <;> simp [Position.translate, Direction.step, AxisSign.coefficient],
    by decide⟩

theorem stepBC : PositiveRouteStep dsys.glue.interactionLaw (q 1 1, tB) (q 1 2, tC) :=
  ⟨⟨1, AxisSign.negative⟩, by
    funext j; fin_cases j <;> simp [Position.translate, Direction.step, AxisSign.coefficient],
    by decide⟩

/-- A positive step reads one glue shared by the child's face `dir` and the parent's
opposite face. -/
theorem step_dec {p p' : Position 2} {t t' : TileType 2 (GluePort ℕ)}
    (h : PositiveRouteStep dsys.glue.interactionLaw (p, t) (p', t')) :
    ∃ dir : Direction 2, ∃ a, Position.translate dir.step p' = p ∧ t' dir = some a ∧
      t dir.opposite = some a := by
  obtain ⟨dir, hd, hb⟩ := h
  have hb' : 0 < GluePhysics.bond (⟨fun _ => 1⟩ : GluePhysics ℕ) (t' dir) (t dir.opposite) :=
    hb
  refine ⟨dir, ?_⟩
  generalize hx : t' dir = x at hb'
  generalize hy : t dir.opposite = y at hb'
  rcases x with _ | a <;> rcases y with _ | b
  · simp [GluePhysics.bond] at hb'
  · simp [GluePhysics.bond] at hb'
  · simp [GluePhysics.bond] at hb'
  · by_cases hab : a = b
    · subst hab; exact ⟨a, hd, rfl, rfl⟩
    · simp [GluePhysics.bond, hab] at hb'

theorem coords_of {v p' p : Position 2} (h : Position.translate v p' = p) :
    p' = q (p 0 - v 0) (p 1 - v 1) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [Position.translate_apply] at h0 h1
  funext j; fin_cases j
  · show p' 0 = p 0 - v 0; omega
  · show p' 1 = p 1 - v 1; omega

/-- Membership in the inventory. -/
def Inv (t : TileType 2 (GluePort ℕ)) : Prop :=
  t = tS ∨ t = tA ∨ t = tA' ∨ t = tB ∨ t = tC

theorem next_of_tS {p' : Position 2} {t' : TileType 2 (GluePort ℕ)} (hinv : Inv t')
    (h : PositiveRouteStep dsys.glue.interactionLaw (q 0 0, tS) (p', t')) :
    p' = q 0 1 ∧ (t' = tA ∨ t' = tA') := by
  obtain ⟨dir, a, hd, h1, h2⟩ := step_dec h
  have hp := coords_of hd
  rcases direction_cases dir with rfl | rfl | rfl | rfl
  all_goals simp [tS, mkTile, Direction.opposite, AxisSign.opposite, east, west, north, south] at h2
  subst h2
  refine ⟨by rw [hp]; simp [Direction.step, south, AxisSign.coefficient], ?_⟩
  rcases hinv with rfl | rfl | rfl | rfl | rfl
  · simp [tS, mkTile, south] at h1
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [tB, mkTile, south] at h1
  · simp [tC, mkTile, south] at h1

theorem next_of_tA {t : TileType 2 (GluePort ℕ)} (ht : t = tA ∨ t = tA') {p' : Position 2}
    {t' : TileType 2 (GluePort ℕ)} (hinv : Inv t')
    (h : PositiveRouteStep dsys.glue.interactionLaw (q 0 1, t) (p', t')) :
    (p' = q 1 1 ∧ t' = tB) ∨ p' = q 0 0 := by
  obtain ⟨dir, a, hd, h1, h2⟩ := step_dec h
  have hp := coords_of hd
  rcases ht with rfl | rfl <;> rcases direction_cases dir with rfl | rfl | rfl | rfl
  all_goals simp [tA, tA', mkTile, Direction.opposite, AxisSign.opposite, east, west, north,
    south] at h2
  all_goals subst h2
  -- west (entering `(1,1)`), for `tA` and `tA'`
  · left
    refine ⟨by rw [hp]; simp [Direction.step, west, AxisSign.coefficient], ?_⟩
    rcases hinv with rfl | rfl | rfl | rfl | rfl
    · simp [tS, mkTile, west] at h1
    · simp [tA, mkTile, west] at h1
    · simp [tA', mkTile, west] at h1
    · rfl
    · simp [tC, mkTile, west] at h1
  · right; rw [hp]; simp [Direction.step, north, AxisSign.coefficient]
  · left
    refine ⟨by rw [hp]; simp [Direction.step, west, AxisSign.coefficient], ?_⟩
    rcases hinv with rfl | rfl | rfl | rfl | rfl
    · simp [tS, mkTile, west] at h1
    · simp [tA, mkTile, west] at h1
    · simp [tA', mkTile, west] at h1
    · rfl
    · simp [tC, mkTile, west] at h1
  · right; rw [hp]; simp [Direction.step, north, AxisSign.coefficient]
  · -- the dangling glue `3` of `tA'`
    exfalso
    rcases hinv with rfl | rfl | rfl | rfl | rfl
    · simp [tS, mkTile, south] at h1
    · simp [tA, mkTile, south] at h1
    · simp [tA', mkTile, south] at h1
    · simp [tB, mkTile, south] at h1
    · simp [tC, mkTile, south] at h1

theorem next_of_tB {p' : Position 2} {t' : TileType 2 (GluePort ℕ)} (hinv : Inv t')
    (h : PositiveRouteStep dsys.glue.interactionLaw (q 1 1, tB) (p', t')) :
    (p' = q 1 2 ∧ t' = tC) ∨ p' = q 0 1 := by
  obtain ⟨dir, a, hd, h1, h2⟩ := step_dec h
  have hp := coords_of hd
  rcases direction_cases dir with rfl | rfl | rfl | rfl
  all_goals simp [tB, mkTile, Direction.opposite, AxisSign.opposite, east, west, north, south] at h2
  all_goals subst h2
  · right; rw [hp]; simp [Direction.step, east, AxisSign.coefficient]
  · left
    refine ⟨by rw [hp]; simp [Direction.step, south, AxisSign.coefficient], ?_⟩
    rcases hinv with rfl | rfl | rfl | rfl | rfl
    · simp [tS, mkTile, south] at h1
    · simp [tA, mkTile, south] at h1
    · simp [tA', mkTile, south] at h1
    · simp [tB, mkTile, south] at h1
    · rfl

/-- **Classification of the h-successful paths at `h = 2`.**  Every one is
`t@(0,1), tB@(1,1), tC@(1,2)` with `t ∈ {tA, tA'}`: the seed's only glue leads north to
`(0,1)`; from there the only seed-avoiding continuation is east into `tB` (the dangling glue of
`tA'` matches nothing); from `tB` the only fresh continuation is north into `tC`, which reaches
height `2` and must end the path. -/
theorem hsuccD {X : TypedPath 2 dsys.glue.interactionLaw} (hX : HSucc dsys 2 X) :
    ∃ t, (t = tA ∨ t = tA') ∧ X.nodes = [(q 0 1, t), (q 1 1, tB), (q 1 2, tC)] := by
  obtain ⟨⟨parent, hanch⟩, hlast, hbelow⟩ := hX
  have hinv : ∀ n ∈ X.nodes, Inv n.2 := by
    intro n hn
    have h := hanch.inventory n hn
    change n.2 ∈ ({tS, tA, tA', tB, tC} : Finset (TileType 2 (GluePort ℕ))) at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h
  have hvac : ∀ n ∈ X.nodes, n.1 ≠ q 0 0 := by
    intro n hn h0
    have hv := hanch.vacant n hn
    change dsys.seed n.1 = none at hv
    rw [h0, seedD_q, if_pos ⟨rfl, rfl⟩] at hv
    cases hv
  have hpar : parent = (q 0 0, tS) := by
    have h := hanch.parent_occupied
    change dsys.seed parent.1 = some parent.2 at h
    obtain ⟨h0, h1⟩ := seedD_cases h
    have hp : parent.1 = q 0 0 := by
      funext j; fin_cases j
      · exact h0
      · exact h1
    rw [hp, seedD_q, if_pos ⟨rfl, rfl⟩] at h
    exact Prod.ext hp (Option.some.inj h).symm
  obtain ⟨⟨xp, xt⟩, rest, hx⟩ : ∃ x rest, X.nodes = x :: rest := by
    cases h : X.nodes with
    | nil => exact absurd h X.ne_nil
    | cons x rest => exact ⟨x, rest, rfl⟩
  have hxhead : X.head = (xp, xt) := by unfold TypedPath.head; simp [hx]
  have hstep0 := hanch.parent_step
  rw [hpar, hxhead] at hstep0
  obtain ⟨hxp, hxt⟩ := next_of_tS (hinv (xp, xt) (by rw [hx]; simp)) hstep0
  subst hxp
  have hch := X.chain
  rw [hx] at hch
  rcases rest with _ | ⟨⟨yp, yt⟩, rest⟩
  · exfalso
    have hl : X.last = (q 0 1, xt) := by unfold TypedPath.last; simp [hx]
    rw [hl] at hlast
    simp at hlast
  rcases next_of_tA hxt (hinv (yp, yt) (by rw [hx]; simp)) (List.isChain_cons_cons.mp hch).1 with
    ⟨hyp, hyt⟩ | hy0
  swap
  · exact absurd hy0 (hvac (yp, yt) (by rw [hx]; simp))
  subst hyp hyt
  have hch' := (List.isChain_cons_cons.mp hch).2
  rcases rest with _ | ⟨⟨zp, zt⟩, rest⟩
  · exfalso
    have hl : X.last = (q 1 1, tB) := by unfold TypedPath.last; simp [hx]
    rw [hl] at hlast
    simp at hlast
  rcases next_of_tB (hinv (zp, zt) (by rw [hx]; simp)) (List.isChain_cons_cons.mp hch').1 with
    ⟨hzp, hzt⟩ | hz1
  swap
  · exfalso
    have hnd := X.nodup
    rw [hx, hz1] at hnd
    simp at hnd
  subst hzp hzt
  rcases rest with _ | ⟨w, rest⟩
  · exact ⟨xt, hxt, hx⟩
  · exfalso
    have := hbelow (q 1 2, tC) (by rw [hx]; simp)
    simp at this

/-! ### The two h-successful paths -/

/-- `P = tA@(0,1), tB@(1,1), tC@(1,2)`. -/
def pathPD : TypedPath 2 dsys.glue.interactionLaw where
  nodes := [(q 0 1, tA), (q 1 1, tB), (q 1 2, tC)]
  ne_nil := by simp
  simple := ⟨by simp [positions],
    List.IsChain.cons_cons stepAB (List.IsChain.cons_cons stepBC (List.isChain_singleton _))⟩

/-- `Q = tA'@(0,1), tB@(1,1), tC@(1,2)`. -/
def pathQD : TypedPath 2 dsys.glue.interactionLaw where
  nodes := [(q 0 1, tA'), (q 1 1, tB), (q 1 2, tC)]
  ne_nil := by simp
  simple := ⟨by simp [positions],
    List.IsChain.cons_cons stepA'B (List.IsChain.cons_cons stepBC (List.isChain_singleton _))⟩

/-- The reference `E = tA@(0,1), tB@(1,1)` of `P`, strictly below `h = 2`. -/
def pathFD : TypedPath 2 dsys.glue.interactionLaw where
  nodes := [(q 0 1, tA), (q 1 1, tB)]
  ne_nil := by simp
  simple := ⟨by simp [positions], List.IsChain.cons_cons stepAB (List.isChain_singleton _)⟩

theorem pathPD_anchored : SeedAnchored dsys seedNodeD pathPD where
  parent_occupied := seedNodeD_occupied
  parent_step := stepSA
  inventory := by
    intro n hn; simp [pathPD] at hn
    rcases hn with rfl | rfl | rfl <;> simp [dsys]
  vacant := by
    intro n hn; simp [pathPD] at hn
    rcases hn with rfl | rfl | rfl <;> exact vacantD_of (by simp)

theorem pathQD_anchored : SeedAnchored dsys seedNodeD pathQD where
  parent_occupied := seedNodeD_occupied
  parent_step := stepSA'
  inventory := by
    intro n hn; simp [pathQD] at hn
    rcases hn with rfl | rfl | rfl <;> simp [dsys]
  vacant := by
    intro n hn; simp [pathQD] at hn
    rcases hn with rfl | rfl | rfl <;> exact vacantD_of (by simp)

theorem pathFD_anchored : SeedAnchored dsys seedNodeD pathFD where
  parent_occupied := seedNodeD_occupied
  parent_step := stepSA
  inventory := by
    intro n hn; simp [pathFD] at hn
    rcases hn with rfl | rfl <;> simp [dsys]
  vacant := by
    intro n hn; simp [pathFD] at hn
    rcases hn with rfl | rfl <;> exact vacantD_of (by simp)

theorem pathPD_hsucc : HSucc dsys 2 pathPD :=
  ⟨⟨seedNodeD, pathPD_anchored⟩, by simp [TypedPath.last, pathPD], by
    intro n hn; simp [pathPD] at hn
    rcases hn with rfl | rfl <;> simp⟩

theorem pathQD_hsucc : HSucc dsys 2 pathQD :=
  ⟨⟨seedNodeD, pathQD_anchored⟩, by simp [TypedPath.last, pathQD], by
    intro n hn; simp [pathQD] at hn
    rcases hn with rfl | rfl <;> simp⟩

theorem pathPD_glue0 : GlueAt 0 pathPD 0 := by
  refine ⟨by simp [pathPD], ?_⟩
  rw [nodeAt_eq pathPD (by simp [pathPD]), nodeAt_eq pathPD (by simp [pathPD])]
  simp [pathPD, HorizontalAt]

theorem pathQD_glue0 : GlueAt 0 pathQD 0 := by
  refine ⟨by simp [pathQD], ?_⟩
  rw [nodeAt_eq pathQD (by simp [pathQD]), nodeAt_eq pathQD (by simp [pathQD])]
  simp [pathQD, HorizontalAt]

theorem pathPD_crosses : Crosses 0 pathPD := ⟨0, pathPD_glue0⟩
theorem pathQD_crosses : Crosses 0 pathQD := ⟨0, pathQD_glue0⟩

theorem pathPD_glueIdx : glueIdx 0 pathPD = 0 := by
  refine glueIdx_eq_of pathPD_glue0 ?_
  intro j hj _
  obtain ⟨hk, hH⟩ := hj
  simp only [pathPD, List.length_cons, List.length_nil] at hk
  rcases j with _ | _ | j
  · rfl
  · exfalso
    rw [nodeAt_eq pathPD (by simp [pathPD]), nodeAt_eq pathPD (by simp [pathPD])] at hH
    simp [pathPD, HorizontalAt] at hH
  · omega

theorem pathQD_glueIdx : glueIdx 0 pathQD = 0 := by
  refine glueIdx_eq_of pathQD_glue0 ?_
  intro j hj _
  obtain ⟨hk, hH⟩ := hj
  simp only [pathQD, List.length_cons, List.length_nil] at hk
  rcases j with _ | _ | j
  · rfl
  · exfalso
    rw [nodeAt_eq pathQD (by simp [pathQD]), nodeAt_eq pathQD (by simp [pathQD])] at hH
    simp [pathQD, HorizontalAt] at hH
  · omega

theorem pathPD_glueRow : glueRow 0 pathPD = 1 := by
  unfold glueRow; rw [pathPD_glueIdx, nodeAt_eq pathPD (by simp [pathPD])]; simp [pathPD]

theorem pathQD_glueRow : glueRow 0 pathQD = 1 := by
  unfold glueRow; rw [pathQD_glueIdx, nodeAt_eq pathQD (by simp [pathQD])]; simp [pathQD]

theorem pathPD_eastKey : eastKey 0 pathPD = 0 := by
  unfold eastKey
  rw [pathPD_glueIdx, nodeAt_eq pathPD (by simp [pathPD]), nodeAt_eq pathPD (by simp [pathPD])]
  simp [pathPD]

theorem pathQD_eastKey : eastKey 0 pathQD = 0 := by
  unfold eastKey
  rw [pathQD_glueIdx, nodeAt_eq pathQD (by simp [pathQD]), nodeAt_eq pathQD (by simp [pathQD])]
  simp [pathQD]

theorem pathPD_lowestEdge : lowestEdge 0 pathPD = (q 0 1, q 1 1) := by
  unfold lowestEdge
  rw [pathPD_glueIdx]
  rfl

/-! ### The tile rank and the ORD2 predecessor -/

/-- A face's glue as a digit (`none ↦ 0`, `some n ↦ n + 1`). -/
def sig (o : GluePort ℕ) : ℕ := o.elim 0 (· + 1)

/-- The fixed tile rank: the base-5 glue signature, injective on the inventory;
`rank tA = 35 < 39 = rank tA'`. -/
def rk : TileRank (GluePort ℕ) where
  inventory := ↑dsys.tileSet
  rank t := sig (t north) + 5 * sig (t east) + 25 * sig (t south) + 125 * sig (t west)
  injOn := by
    intro x hx y hy h
    have hx' : x ∈ ({tS, tA, tA', tB, tC} : Finset (TileType 2 (GluePort ℕ))) := hx
    have hy' : y ∈ ({tS, tA, tA', tB, tC} : Finset (TileType 2 (GluePort ℕ))) := hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert h; decide)

theorem rk_inventory : ∀ t ∈ dsys.tileSet, t ∈ rk.inventory := fun _ ht => ht

/-- `Q ≺ P` in ORD2: equal numeric keys (both cross `ℓ` east at row `1`), and `P`'s
post-`ℓ` suffix has more priority, decided at its first node by the smaller rank of `tA`. -/
theorem pathQD_before (code : TypedPath 2 dsys.glue.interactionLaw → ℕ) :
    SuccessfulOrder 0 rk code pathQD pathPD := by
  refine successfulOrder_of_suffix
    ⟨by rw [crossKey_eq_zero pathQD_crosses, crossKey_eq_zero pathPD_crosses],
      by rw [pathQD_glueRow, pathPD_glueRow], by rw [pathQD_eastKey, pathPD_eastKey]⟩ ?_
  rw [postSuffix_eq pathQD_crosses, postSuffix_eq pathPD_crosses, pathQD_glueIdx, pathPD_glueIdx]
  exact ⟨0, rfl, (q 0 1, tA'), (q 0 1, tA), rfl, rfl, Or.inr ⟨rfl, by decide⟩⟩

/-! ### The history -/

/-- The one-stage history replaying `E = pathFD` (the reference of `P`). -/
abbrev refsD : List (Option (Reference dsys)) := [some ⟨seedNodeD, pathFD⟩]

theorem retainedD : retainedAt dsys refsD 0 = pathFD.nodes :=
  retained_single fun n hn => pathFD_anchored.vacant n hn

theorem alphaD_q01 : historyState dsys refsD 1 (q 0 1) = some tA :=
  retainedAt_placed refsD (r := 0) (by omega) (q 0 1, tA) (by rw [retainedD]; simp [pathFD])

theorem alphaD_q11 : historyState dsys refsD 1 (q 1 1) = some tB :=
  retainedAt_placed refsD (r := 0) (by omega) (q 1 1, tB) (by rw [retainedD]; simp [pathFD])

theorem alphaD_q12 : historyState dsys refsD 1 (q 1 2) = none := by
  rcases hα : historyState dsys refsD 1 (q 1 2) with _ | t
  · rfl
  · exfalso
    rcases historyState_value_cases refsD 1 hα with h | ⟨r, hr, hm⟩
    · rw [seedD_q, if_neg (by simp)] at h; cases h
    · have hr0 : r = 0 := by omega
      subst hr0
      rw [retainedD] at hm
      simp [pathFD] at hm

/-- **INV's predecessor premise holds non-vacuously.**  Every ORD2-predecessor of `P` among
the h-successful paths conflicts with `α = σ ∪ E`; `pathQD` is such a predecessor, and its
conflict is the old tile `tA` at `(0,1)`. -/
theorem predD (code : TypedPath 2 dsys.glue.interactionLaw → ℕ) :
    ∀ Q, HSucc dsys 2 Q → SuccessfulOrder 0 rk code Q pathPD →
      Conflict (historyState dsys refsD 1) Q.nodes := by
  intro Q hQ hlt
  obtain ⟨t, ht, hnodes⟩ := hsuccD hQ
  rcases ht with rfl | rfl
  · exfalso
    have : Q = pathPD := TypedPath.ext_nodes hnodes
    subst this
    exact successfulOrder_irrefl _ hlt
  · exact ⟨(q 0 1, tA'), by rw [hnodes]; simp, tA, alphaD_q01, tA_ne_tA'⟩

/-- The predecessor premise is not vacuous: `pathQD` is h-successful, comes before `P`, and
conflicts with `α`. -/
theorem inv_predecessor_example (code : TypedPath 2 dsys.glue.interactionLaw → ℕ) :
    HSucc dsys 2 pathQD ∧ SuccessfulOrder 0 rk code pathQD pathPD ∧
      Conflict (historyState dsys refsD 1) pathQD.nodes :=
  ⟨pathQD_hsucc, pathQD_before code, predD code _ pathQD_hsucc (pathQD_before code)⟩

/-- **FL4 is non-vacuous** (`recordedGamma_route_or_bridge`), with INV's predecessor premise
realized by the classification `hsuccD` and the genuine predecessor `pathQD`.  On `dsys`
(`h = 2`, `c = 0`, rank `rk`, any code): the history has one active stage replaying the valid
reference `E = tA@(0,1), tB@(1,1)` whose original is `P = pathPD` itself; `P` is h-successful,
crosses `ℓ` at `g* = ((0,1),(1,1))` and ends at `(1,2)`, right of `ℓ`; it is compatible with
`α = σ ∪ E`; the retained prefix contains `P[0..κ]` with `κ = 1 = p + 1`; and
`τ = P[1] = (1,1)`
is the last tile of `P` in `α`.  FL4 then gives: no seed cell reaches `τ` in `Γ` without `g*`;
`g*` is a bridge of the recorded graph `Γ`; and every retained prefix through `τ` traverses
`g*` as `P` does. -/
theorem fl4_example (code : TypedPath 2 dsys.glue.interactionLaw → ℕ) :
    (∀ z ∈ Configuration.support dsys.seed,
      ¬(dropEdge (recordedGraph dsys (historyWords dsys refsD)) (q 0 1) (q 1 1)).Reachable z
        (q 1 1)) ∧
      ((recordedGraph dsys (historyWords dsys refsD)).Adj (q 0 1) (q 1 1) ∧
        ¬(dropEdge (recordedGraph dsys (historyWords dsys refsD)) (q 0 1) (q 1 1)).Reachable
          (q 0 1) (q 1 1)) ∧
      ∀ (r : ℕ) (R : Reference dsys), refsD[r]? = some (some R) →
        q 1 1 ∈ positions (retainedAt dsys refsD r) →
        ∃ k, ∃ hk : k + 1 < (retainedAt dsys refsD r).length,
          ((retainedAt dsys refsD r)[k]'(by omega)).1 = q 0 1 ∧
            ((retainedAt dsys refsD r)[k + 1]).1 = q 1 1 := by
  have hrefs : ∀ R, some R ∈ refsD → R.Valid dsys 2 := by
    intro R hR
    simp only [refsD, List.mem_singleton, Option.some.injEq] at hR
    subst hR
    refine ⟨pathFD_anchored, ?_⟩
    intro n hn; simp [pathFD] at hn
    rcases hn with rfl | rfl <;> simp
  have hcompat : Configuration.Compatible (historyState dsys refsD 1) (asm pathPD.nodes) := by
    refine historyState_compatible_of_subset (fun n hn => pathPD_anchored.vacant n hn) ?_
    intro r hr n hn
    have hr0 : r = 0 := by omega
    subst hr0
    rw [retainedD] at hn
    simp [pathFD] at hn
    rcases hn with rfl | rfl <;> simp [pathPD]
  obtain ⟨h1, h2, h3⟩ := recordedGamma_route_or_bridge dsys dsys_temp 2 0 rk code refsD
    (fun _ => pathPD) pathPD
    (fun p t hp => by have := seedD_cases hp; omega) hrefs pathPD_hsucc pathPD_crosses
    (by simp [TypedPath.last, pathPD]) (fun x t hx => by have := seedD_cases hx; omega)
    (by
      intro r R hR
      obtain ⟨-, rfl⟩ := single_ref hR
      exact ⟨by simp [seedNodeD], by simp [pathFD, TypedPath.head]⟩)
    (fun _ _ _ => pathPD_crosses) (fun _ _ _ => Or.inr rfl)
    (by
      intro r R hR k hk
      obtain ⟨-, rfl⟩ := single_ref hR
      obtain ⟨hk, -⟩ := hk
      change glueRow 0 pathPD ≤ (posAt pathFD k) 1
      rw [pathPD_glueRow]
      simp only [pathFD, List.length_cons, List.length_nil] at hk
      rcases k with _ | k
      · rw [posAt_eq pathFD (by simp [pathFD])]; simp [pathFD]
      · omega)
    (by
      intro r R hR
      obtain ⟨-, rfl⟩ := single_ref hR
      refine ⟨0, by simp [pathFD], ?_, ?_⟩
      · show posAt pathFD 0 = posAt pathPD (glueIdx 0 pathPD)
        rw [pathPD_glueIdx]; rfl
      · show posAt pathFD (0 + 1) = posAt pathPD (glueIdx 0 pathPD + 1)
        rw [pathPD_glueIdx]; rfl)
    hcompat (predD code) 0 _ rfl 1 (by rw [pathPD_glueIdx]) (by simp [pathPD])
    (by rw [retainedD]; exact ⟨[], rfl⟩) 1 (by simp [pathPD])
    (by
      show historyState dsys refsD 1 (q 1 1) ≠ none
      rw [alphaD_q11]; simp)
    (by
      intro k hk h1k
      have hk2 : k = 2 := by simp [pathPD] at hk; omega
      subst hk2
      exact alphaD_q12)
  rw [pathPD_lowestEdge] at h1 h2 h3
  exact ⟨h1, h2, fun r R hr hm => (h3 r R hr hm).1⟩

end RouteExample

end MW17
end Tile
