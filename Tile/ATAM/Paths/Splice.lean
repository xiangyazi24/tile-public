/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Compatible

/-!
# Last-contact splice

Plan §7.10 row `ATAM/Paths/Splice` (node PATH7; MW17 splice `F^k_{0..a} ++ P_{b+1..}` with
`b` maximal, F r02 B-new4, P r02 E3 steps 1–4).

Let `F` be a seed-anchored typed path lying strictly below height `h` along an axis `ax`, and
let `P` be a seed-anchored path that is *height-last* at `h` (its last node is at height `h`,
all earlier nodes strictly below; `HeightLast`), compatible with `F` in the core sense.  Let
`b` be the **last** index of `P` whose position lies in `F` (contact existence is a
hypothesis), at `F`-index `a`.  Then `b` is not the final index of `P`, the contact is a full
typed equality `F[a] = P[b]`, the tail `P[b+1..]` is fresh (it avoids every position of `F`),
and

```text
Q = F[0..a] ++ P[b+1..last]
```

is a typed path (simple, positive), seed-anchored through `F`'s parent, height-last at `h`
with the same last node as `P`, realised by an exact `PlacementRun` from the seed, and
compatible with every configuration with which both `F` and `P` are compatible.

`HeightLast` is the generic geometric part of MW17's h-successful paths (H1 adds seed
anchoring, which is kept separate here as `SeedAnchored`).

## Exported declarations (plan §7.10 row `ATAM/Paths/Splice`)

* `Tile.ATAM.Paths.TypedPath.HeightLast` — last node at height `h`, earlier nodes below
  [PATH7 input/output].
* `Tile.ATAM.Paths.lastContact_splice` — PATH7.
* Non-vacuity example in `Tile.ATAM.Paths.Example` (the line system: `F = [1]`,
  `P = [1, 2]`, height `2`).
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry TypedWord

variable {d : ℕ} {PortState : Type*}

/-- A typed path is *height-last at `h` along axis `ax`*: its last node has coordinate `h`
and every earlier node has coordinate strictly below `h`. -/
def TypedPath.HeightLast {law : Model.InteractionLaw PortState} (ax : Fin d) (h : ℤ)
    (P : TypedPath d law) : Prop :=
  P.last.1 ax = h ∧ ∀ n ∈ P.nodes.dropLast, n.1 ax < h

variable {Label : Type*} [DecidableEq Label]

/-- **PATH7 (last-contact splice).**  At temperature one, let `F` be seed-anchored through
`parentF` and strictly below `h` (axis `ax`); let `P` be seed-anchored, height-last at `h`
and compatible with `F` (`Configuration.Compatible (asm F) (asm P)`).  Let `b` be the last
`P`-index whose position lies in `F`, attained at `F`-index `a`.  Then

1. `b + 1 < |P|` (the contact is not `P`'s final node);
2. `F[a] = P[b]` as typed nodes (full typed contact);
3. every node of `P[b+1..]` is at a position outside `F` (fresh tail);
4. `Q = F[0..a] ++ P[b+1..]` is a typed path, seed-anchored through `parentF`,
   height-last at `h` with `Q.last = P.last`, realised by an exact `PlacementRun` from the
   seed state placing `Q` in order, and compatible (core sense) with every configuration `γ`
   compatible with both `asm F` and `asm P`. -/
theorem lastContact_splice (S : System d Label) (htemperature : S.TemperatureOne)
    (ax : Fin d) (h : ℤ) {parentF parentP : Node d (GluePort Label)}
    {F P : TypedPath d S.glue.interactionLaw}
    (hF : SeedAnchored S parentF F) (hFbelow : ∀ n ∈ F.nodes, n.1 ax < h)
    (hP : SeedAnchored S parentP P) (hPsucc : P.HeightLast ax h)
    (hcompat : Configuration.Compatible (asm F.nodes) (asm P.nodes))
    {a b : ℕ} (ha : a < F.nodes.length) (hb : b < P.nodes.length)
    (hcontact : (F.nodes[a]).1 = (P.nodes[b]).1)
    (hlast : ∀ k (hk : k < P.nodes.length), b < k → (P.nodes[k]).1 ∉ positions F.nodes) :
    b + 1 < P.nodes.length ∧ F.nodes[a] = P.nodes[b] ∧
      (∀ n ∈ P.nodes.drop (b + 1), n.1 ∉ positions F.nodes) ∧
      ∃ Q : TypedPath d S.glue.interactionLaw,
        Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1) ∧
          SeedAnchored S parentF Q ∧ Q.HeightLast ax h ∧ Q.last = P.last ∧
          (∃ β : S.State,
            S.PlacementRun S.seedState (Q.nodes.map (System.placementOfNode S)) β ∧
              ∀ n ∈ Q.nodes, β.1 n.1 = some n.2) ∧
          ∀ γ : RawAssembly d (GluePort Label),
            Configuration.Compatible γ (asm F.nodes) →
              Configuration.Compatible γ (asm P.nodes) →
                Configuration.Compatible γ (asm Q.nodes) := by
  -- (2) full typed contact
  have hFa : F.nodes[a] ∈ F.nodes := List.getElem_mem ha
  have hPb : P.nodes[b] ∈ P.nodes := List.getElem_mem hb
  have htype : (F.nodes[a]).2 = (P.nodes[b]).2 :=
    hcompat _ _ _ (asm_of_mem F.nodup hFa) (hcontact ▸ asm_of_mem P.nodup hPb)
  have hnode : F.nodes[a] = P.nodes[b] := Prod.ext hcontact htype
  -- (1) the contact is not final
  have hlastidx : P.last = P.nodes[P.nodes.length - 1]'(by omega) := by
    unfold TypedPath.last
    rw [List.getLast_eq_getElem]
  have hnonfinal : b + 1 < P.nodes.length := by
    by_contra hcon
    have hbeq : b = P.nodes.length - 1 := by omega
    have h1 := hFbelow _ hFa
    rw [hnode] at h1
    have h2 := hPsucc.1
    rw [hlastidx] at h2
    simp only [hbeq] at h1
    omega
  -- (3) fresh tail
  have hfresh : ∀ n ∈ P.nodes.drop (b + 1), n.1 ∉ positions F.nodes := by
    intro n hn
    rcases List.mem_iff_getElem.mp hn with ⟨k, hk, rfl⟩
    rw [List.getElem_drop]
    simp only [List.length_drop] at hk
    exact hlast _ (by omega) (by omega)
  -- the two pieces
  set A := F.nodes.take (a + 1) with hA
  set B := P.nodes.drop (b + 1) with hB
  have hAne : A ≠ [] := by
    rw [hA]
    intro hnil
    rw [List.take_eq_nil_iff] at hnil
    rcases hnil with h0 | h0
    · omega
    · exact F.ne_nil h0
  have hBne : B ≠ [] := by
    rw [hB]
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at this
    omega
  have hAsub : ∀ n ∈ A, n ∈ F.nodes := fun n hn => List.mem_of_mem_take hn
  have hBsub : ∀ n ∈ B, n ∈ P.nodes := fun n hn => List.mem_of_mem_drop hn
  have hlastA : A.getLast? = some (F.nodes[a]) := by
    rw [hA, List.getLast?_take]
    simp [ha]
  have hheadB : B.head? = some (P.nodes[b + 1]) := by
    rw [hB, List.head?_drop]
    simp [hnonfinal]
  have hsimple : SimplePositive S.glue.interactionLaw (A ++ B) := by
    rw [simplePositive_append]
    refine ⟨F.simple.take _, P.simple.drop _, ?_, ?_⟩
    · intro x hx y hy hxy
      subst hxy
      rcases mem_positions.mp hy with ⟨n, hn, rfl⟩
      rcases mem_positions.mp hx with ⟨m, hm, hmn⟩
      exact hfresh n hn (mem_positions.mpr ⟨m, hAsub m hm, hmn⟩)
    · intro x hx y hy
      rw [hlastA, Option.mem_some_iff] at hx
      rw [hheadB, Option.mem_some_iff] at hy
      subst hx hy
      rw [hnode]
      exact P.chain.getElem b hnonfinal
  let Q : TypedPath d S.glue.interactionLaw :=
    { nodes := A ++ B
      ne_nil := by simp [hAne]
      simple := hsimple }
  have hQnodes : Q.nodes = A ++ B := rfl
  have hQmem : ∀ n ∈ Q.nodes, n ∈ F.nodes ∨ n ∈ P.nodes := by
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact Or.inl (hAsub n hn)
    · exact Or.inr (hBsub n hn)
  have hQhead : Q.head = F.head := by
    have h1 : Q.nodes.head? = some Q.head := List.head?_eq_head Q.ne_nil
    have h2 : F.nodes.head? = some F.head := List.head?_eq_head F.ne_nil
    have h3 : Q.nodes.head? = F.nodes.head? := by
      rw [hQnodes, List.head?_append, hA, List.head?_take, h2]
      simp
    rw [h1, h2] at h3
    exact Option.some.inj h3
  have hQlast : Q.last = P.last := by
    have h1 : Q.nodes.getLast? = some Q.last := List.getLast?_eq_getLast Q.ne_nil
    have h2 : P.nodes.getLast? = some P.last := List.getLast?_eq_getLast P.ne_nil
    have h3 : Q.nodes.getLast? = P.nodes.getLast? := by
      rw [hQnodes, List.getLast?_append, hB, List.getLast?_drop,
        if_neg (show ¬ P.nodes.length ≤ b + 1 by omega), h2]
      simp
    rw [h1, h2] at h3
    exact Option.some.inj h3
  have hanch : SeedAnchored S parentF Q :=
    { parent_occupied := hF.parent_occupied
      parent_step := by rw [hQhead]; exact hF.parent_step
      inventory := fun n hn => (hQmem n hn).elim (hF.inventory n) (hP.inventory n)
      vacant := fun n hn => (hQmem n hn).elim (hF.vacant n) (hP.vacant n) }
  have hdropP : P.nodes.dropLast = P.nodes.take (b + 1) ++ B.dropLast := by
    conv_lhs => rw [← List.take_append_drop (b + 1) P.nodes]
    rw [List.dropLast_append_of_ne_nil hBne]
  have hsucc : Q.HeightLast ax h := by
    refine ⟨hQlast ▸ hPsucc.1, ?_⟩
    intro n hn
    simp only [hQnodes, List.dropLast_append_of_ne_nil hBne, List.mem_append] at hn
    rcases hn with hn | hn
    · exact hFbelow n (hAsub n hn)
    · exact hPsucc.2 n (by rw [hdropP]; exact List.mem_append_right _ hn)
  refine ⟨hnonfinal, hnode, hfresh, Q, rfl, hanch, hsucc, hQlast, ?_, ?_⟩
  · rcases anchored_placementRun S htemperature hanch with ⟨β, hrun, _, hplaced, _⟩
    exact ⟨β, hrun, hplaced⟩
  · intro γ hγF hγP
    rw [compatible_iff_compatibleWith Q.nodup] at ⊢
    rw [compatible_iff_compatibleWith F.nodup] at hγF
    rw [compatible_iff_compatibleWith P.nodup] at hγP
    intro n hn
    exact (hQmem n hn).elim (hγF n) (hγP n)

/-! ## Non-vacuity -/

namespace Example

/-- The one-node seed-anchored path `[1]` of the line system. -/
def onePath : TypedPath 1 lineSystem.glue.interactionLaw := TypedPath.single (pt 1, lineTile)

theorem onePath_anchored : SeedAnchored lineSystem seedNode onePath where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, onePath] using pt_step 0
  inventory := by
    intro n hn
    simp only [onePath, TypedPath.single_nodes, List.mem_singleton] at hn
    subst hn
    exact Finset.mem_singleton_self _
  vacant := by
    intro n hn
    simp only [onePath, TypedPath.single_nodes, List.mem_singleton] at hn
    subst hn
    exact pt_vacant (by decide)

/-- PATH7 on the line system: `F = [1]` (below height `2`), `P = [1, 2]` (height-last at `2`),
last contact `b = 0` at `a = 0`; the splice is `[1, 2]`. -/
example : ∃ Q : TypedPath 1 lineSystem.glue.interactionLaw,
    Q.nodes = [(pt 1, lineTile), (pt 2, lineTile)] ∧ SeedAnchored lineSystem seedNode Q ∧
      Q.HeightLast 0 2 := by
  have hcompat : Configuration.Compatible (asm onePath.nodes) (asm twoPath.nodes) := by
    intro p x y hx hy
    have hx' := mem_of_asm_eq_some hx
    have hy' := mem_of_asm_eq_some hy
    simp only [onePath, twoPath, TypedPath.single_nodes, List.mem_cons, List.mem_singleton,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hx' hy'
    rcases hx' with ⟨-, rfl⟩
    rcases hy' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  rcases lastContact_splice lineSystem lineSystem_temperatureOne 0 2 onePath_anchored
      (by
        intro n hn
        simp only [onePath, TypedPath.single_nodes, List.mem_singleton] at hn
        subst hn
        simp [pt])
      twoPath_anchored
      ⟨by simp [TypedPath.last, twoPath, pt], by
        intro n hn
        simp only [twoPath, List.dropLast_cons_cons, List.dropLast_singleton,
          List.mem_singleton] at hn
        subst hn
        simp [pt]⟩
      hcompat (a := 0) (b := 0) (by simp [onePath]) (by simp [twoPath]) rfl
      (by
        intro k hk hbk hmem
        have hk1 : k = 1 := by simp [twoPath] at hk; omega
        subst hk1
        simp only [onePath, twoPath, TypedPath.single_nodes, positions_cons, positions_nil,
          List.mem_singleton] at hmem
        have := congrFun hmem 0
        simp [pt] at this) with
    ⟨_, _, _, Q, hQ, hanch, hsucc, _⟩
  refine ⟨Q, ?_, hanch, hsucc⟩
  rw [hQ]
  rfl

end Example

end Paths
end ATAM
end Tile
