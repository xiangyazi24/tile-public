/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingPassWriters

/-!
# Registered station chains of an actual outgoing pass

An outgoing station pass is a family `st : Fin L → SourcePiece` of column stations whose only
source joins go from the completed column `c` to column `c+1`, whose nonzero columns are not stage
entries, and which are not OUT stations. For such a family, `station_chain_writer`: an actual
registered occurrence at column `c` has actual earlier registrations of every index of every
earlier column, and of every earlier index of its own column, all in its frame.

`route_station_writer` adds the route piece entered by a join from the completed last column.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A column-station family with its exact source join and entry shape. -/
structure StationFamily (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (L : Nat) where
  st : Fin L → SourcePiece
  notOut : ∀ c, NotOutStation (st c)
  join : ∀ (c : Fin L) (b : SourcePiece), PieceJoin b (st c) → 0 < c.val →
    ∃ c' : Fin L, c'.val + 1 = c.val ∧ b = st c'
  notEntry : ∀ (c : Fin L) (r : Occurrence), r.source = st c → 0 < c.val →
    ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r)

/-- **Station chain.** -/
theorem station_chain_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    {L : Nat} (S : StationFamily code hcode hseed L) :
    ∀ (n : Nat) (c : Fin L), c.val = n →
      ∀ (p : history.NonseedOccurrence) (hp : history.rank p < N)
      (r : Occurrence), (T.1 p hp).source = .outgoing r → r.source = S.st c →
      ∀ (c' : Fin L) (k : Nat),
        (c'.val < c.val ∧ k < ((S.st c').moves r.frame.turn).length) ∨
          (c' = c ∧ k ≤ r.index.val) →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (w : Occurrence),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
          w.source = S.st c' ∧ w.frame = r.frame ∧ w.index.val = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc p hp r registered piece c' k bound
    rcases bound with ⟨less, hk⟩ | ⟨rfl, hk⟩
    · obtain ⟨a0, ha0, r0, h0, s0, f0, i0⟩ :=
        piece_index_writer T _ p hp rfl r registered (piece ▸ S.notOut c) 0 (Nat.zero_le _)
      have pos : 0 < c.val := by omega
      obtain ⟨a1, ha1, b, h1, join, f1, last⟩ :=
        join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ piece ▸ S.notOut c) i0
          (S.notEntry c r0 (s0.trans piece) pos)
      obtain ⟨c'', hc'', hb⟩ := S.join c b.source (by rw [← piece, ← s0]; exact join) pos
      have bound : (c'.val < c''.val ∧ k < ((S.st c').moves b.frame.turn).length) ∨
          (c' = c'' ∧ k ≤ b.index.val) := by
        by_cases lt : c'.val < c''.val
        · exact Or.inl ⟨lt, by rw [f1, f0]; exact hk⟩
        · have eq : c' = c'' := Fin.ext (by omega)
          subst eq
          refine Or.inr ⟨rfl, ?_⟩
          have hl : (b.source.moves b.frame.turn).length = ((S.st c').moves
              r.frame.turn).length := by
            rw [hb, f1, f0]
          omega
      obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        ih c''.val (by omega) c'' rfl a1 (lt_trans ha1 (lt_of_le_of_lt ha0 hp)) b h1 hb
          c' k bound
      exact ⟨a, le_trans ha (le_trans (le_of_lt ha1) ha0), w, hw, ws, wf.trans (f1.trans f0), wi⟩
    · obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        piece_index_writer T _ p hp rfl r registered (piece ▸ S.notOut _) k hk
      exact ⟨a, ha, w, hw, ws.trans piece, wf, wi⟩

/-- **Route after the stations.** A registered route occurrence whose piece is entered (at
index zero, not as a stage entry) only by a join from the completed last station column has
actual earlier registrations of every index of every station column, in its frame. -/
theorem route_station_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    {L : Nat} (S : StationFamily code hcode hseed L)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (hnot : NotOutStation r.source)
    (notEntry : ∀ r' : Occurrence, r'.source = r.source →
      ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r'))
    (rjoin : ∀ b : SourcePiece, PieceJoin b r.source → ∃ c : Fin L, c.val + 1 = L ∧ b = S.st c)
    (c' : Fin L) (k : Fin ((S.st c').moves r.frame.turn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (w : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing w ∧
      w.source = S.st c' ∧ w.frame = r.frame ∧ w.index.val = k.val := by
  obtain ⟨a0, ha0, r0, h0, s0, f0, i0⟩ :=
    piece_index_writer T _ p hp rfl r registered hnot 0 (Nat.zero_le _)
  obtain ⟨a1, ha1, b, h1, join, f1, last⟩ :=
    join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ hnot) i0 (notEntry r0 s0)
  obtain ⟨c, hcL, hb⟩ := rjoin b.source (by rw [← s0]; exact join)
  have bound : (c'.val < c.val ∧ k.val < ((S.st c').moves b.frame.turn).length) ∨
      (c' = c ∧ k.val ≤ b.index.val) := by
    by_cases lt : c'.val < c.val
    · exact Or.inl ⟨lt, by rw [f1, f0]; exact k.isLt⟩
    · have eq : c' = c := Fin.ext (by have := c'.isLt; omega)
      subst eq
      refine Or.inr ⟨rfl, ?_⟩
      have hl : (b.source.moves b.frame.turn).length = ((S.st c').moves r.frame.turn).length := by
        rw [hb, f1, f0]
      have := k.isLt
      omega
  obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
    station_chain_writer T S c.val c rfl a1 (lt_trans ha1 (lt_of_le_of_lt ha0 hp)) b h1 hb
      c' k.val bound
  exact ⟨a, lt_of_le_of_lt ha (lt_of_lt_of_le ha1 ha0), w, hw, ws, wf.trans (f1.trans f0), wi⟩

#print axioms station_chain_writer
#print axioms route_station_writer

end Tile.Construction.Passes.Out.OutgoingStationChain
