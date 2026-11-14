/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.InventoryReplay
public import Tile.ATAM.InventoryExtension

@[expose] public section


/-!
# Forced prefixes under inert inventory changes

An inventory change preserves a recorded forced prefix when it retains every
scheduled tile and every newly admitted tile is inert at each recorded
pre-state. Old tiles may be removed. The supplied target states must have the
same raw assemblies, and the two systems must share their interaction law and
temperature. No condition is imposed on the frontier after the final step.

For a pure inventory extension, `System.liftState` supplies the target states.
`ForcedPrefix.take` first restricts any prefix to the desired number of steps.
-/

namespace Tile.ATAM.ForcedPrefix

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

section Transport

variable {S T : System d Label} {N : ℕ}
    (P : ForcedPrefix S N)
    (st : Fin (N + 1) → T.State)
    (hlaw : T.glue.interactionLaw = S.glue.interactionLaw)
    (htemperature : T.temperature = S.temperature)
    (hraw : ∀ i, (st i).1 = (P.state i).1)
    (hstock : ∀ i : Fin N, P.tile i ∈ T.tileSet)
    (hinert : ∀ (i : Fin N) p t, t ∈ T.tileSet → t ∉ S.tileSet →
      ¬ T.CanAttach (st i.castSucc) p t)

/-- Preserve the recorded forced moves across an inventory change whose new
tiles cannot attach at any recorded pre-state. -/
def rebuild_of_inert : ForcedPrefix T N := by
  classical
  let legalT : ∀ i : Fin N,
      T.CanAttach (st i.castSucc) (P.pos i) (P.tile i) :=
    fun i => System.canAttach_of_same_raw
      hlaw htemperature (hraw i.castSucc) (hstock i) (P.legal i)
  refine
    { state := st
      pos := P.pos
      tile := P.tile
      legal := legalT
      next := ?_
      unique := ?_ }
  · intro i
    apply Subtype.ext
    rw [T.attachState_val, hraw i.castSucc, hraw i.succ]
    exact (P.state_succ_raw i).symm
  · intro i p t
    constructor
    · intro hattach
      by_cases hold : t ∈ S.tileSet
      · exact (P.unique i p t).mp
          (System.canAttach_of_same_raw hlaw.symm htemperature.symm
            (hraw i.castSucc).symm hold hattach)
      · exact (hinert i p t hattach.1 hold hattach).elim
    · rintro ⟨rfl, rfl⟩
      exact legalT i

@[simp]
theorem rebuild_of_inert_state (i : Fin (N + 1)) :
    (P.rebuild_of_inert st hlaw htemperature hraw hstock hinert).state i = st i := rfl

@[simp]
theorem rebuild_of_inert_pos (i : Fin N) :
    (P.rebuild_of_inert st hlaw htemperature hraw hstock hinert).pos i = P.pos i := rfl

@[simp]
theorem rebuild_of_inert_tile (i : Fin N) :
    (P.rebuild_of_inert st hlaw htemperature hraw hstock hinert).tile i = P.tile i := rfl

end Transport

section Extension

variable {S : System d Label} {N : ℕ}
    (P : ForcedPrefix S N)
    (added : Finset (TileType d (GluePort Label)))
    (hinert : ∀ (i : Fin N) p t, t ∈ added → t ∉ S.tileSet →
      ¬ (S.extendInventory added).CanAttach
        (S.liftState added (P.state i.castSucc)) p t)

/-- Lift a forced prefix into an extended inventory. Only genuinely new added
tiles require an inertness proof, and only at the recorded pre-states. -/
def extendInventory_of_inert : ForcedPrefix (S.extendInventory added) N := by
  apply P.rebuild_of_inert (fun i => S.liftState added (P.state i)) rfl
    (S.extendInventory_temperature added) (fun i => S.liftState_val added (P.state i))
  · intro i
    exact Finset.mem_union_left added (P.legal i).1
  · intro i p t hstock hnew
    have hadded : t ∈ added := (Finset.mem_union.mp hstock).resolve_left hnew
    exact hinert i p t hadded hnew

@[simp]
theorem extendInventory_of_inert_state (i : Fin (N + 1)) :
    (P.extendInventory_of_inert added hinert).state i =
      S.liftState added (P.state i) := rfl

@[simp]
theorem extendInventory_of_inert_pos (i : Fin N) :
    (P.extendInventory_of_inert added hinert).pos i = P.pos i := rfl

@[simp]
theorem extendInventory_of_inert_tile (i : Fin N) :
    (P.extendInventory_of_inert added hinert).tile i = P.tile i := rfl

end Extension

section Truncation

variable {S : System d Label} {N k : ℕ}

/-- Retain the first `k` placements and their `k + 1` states. This includes
both the empty prefix and the entire original prefix. -/
def take (P : ForcedPrefix S N) (hk : k ≤ N) : ForcedPrefix S k where
  state i := P.state (Fin.castLE (Nat.succ_le_succ hk) i)
  pos i := P.pos (Fin.castLE hk i)
  tile i := P.tile (Fin.castLE hk i)
  legal i := P.legal (Fin.castLE hk i)
  next i := P.next (Fin.castLE hk i)
  unique i p t := P.unique (Fin.castLE hk i) p t

@[simp]
theorem take_state (P : ForcedPrefix S N) (hk : k ≤ N) (i : Fin (k + 1)) :
    (P.take hk).state i = P.state (Fin.castLE (Nat.succ_le_succ hk) i) := rfl

@[simp]
theorem take_pos (P : ForcedPrefix S N) (hk : k ≤ N) (i : Fin k) :
    (P.take hk).pos i = P.pos (Fin.castLE hk i) := rfl

@[simp]
theorem take_tile (P : ForcedPrefix S N) (hk : k ≤ N) (i : Fin k) :
    (P.take hk).tile i = P.tile (Fin.castLE hk i) := rfl

end Truncation

end Tile.ATAM.ForcedPrefix

#print axioms Tile.ATAM.ForcedPrefix.rebuild_of_inert
#print axioms Tile.ATAM.ForcedPrefix.rebuild_of_inert_state
#print axioms Tile.ATAM.ForcedPrefix.rebuild_of_inert_pos
#print axioms Tile.ATAM.ForcedPrefix.rebuild_of_inert_tile
#print axioms Tile.ATAM.ForcedPrefix.extendInventory_of_inert
#print axioms Tile.ATAM.ForcedPrefix.extendInventory_of_inert_state
#print axioms Tile.ATAM.ForcedPrefix.extendInventory_of_inert_pos
#print axioms Tile.ATAM.ForcedPrefix.extendInventory_of_inert_tile
#print axioms Tile.ATAM.ForcedPrefix.take
#print axioms Tile.ATAM.ForcedPrefix.take_state
#print axioms Tile.ATAM.ForcedPrefix.take_pos
#print axioms Tile.ATAM.ForcedPrefix.take_tile
