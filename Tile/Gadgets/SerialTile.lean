/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.TileType

/-!
# Two-port tiles for serial paths, with the shadowing defect made unexpressible

A gadget that walks a private route places tiles with exactly two live faces:
one it arrives through and one it leaves by.  The counter protocol builds such
tiles from a face *list* read first-match-wins, and `ERRATA` F2 records what that
costs — a row naming a direction already named is silently unreachable, the tile
is not what its constructor says, and one family ends up contributing a tile no
well-formed role produces.

The defect was possible because nothing forced the two directions to differ.
Here they cannot coincide: `dirs_ne` is a field, so a serial tile with both ports
on one face is not a tile that failed to typecheck, it is a tile that cannot be
written down.  The faces are then assigned by an explicit conditional rather than
by a lookup, so there is no first match to win.

## What a serial tile does not determine

Stated here rather than discovered later: swapping the two ports *together with*
their glues yields the same tile.  A two-port tile is unoriented — nothing in it
says which end is the entrance.  What orients a route is which glue is available
where, not the tile.  `tile_swap` is that fact, and it is the reason a route
proof must argue from the assembly and not from the inventory alone.
-/

namespace Tile
namespace Gadgets

open Tile.ATAM

variable {d : ℕ} {Label : Type*}

/-- The two live faces of a serial tile, with the proof that they are distinct
carried as data. -/
structure SerialPorts (d : ℕ) (Label : Type*) where
  /-- The face the route arrives through. -/
  inDir : Tile.Geometry.Direction d
  /-- The face the route leaves by. -/
  outDir : Tile.Geometry.Direction d
  /-- The glue consumed on arrival. -/
  inGlue : Label
  /-- The glue published on departure. -/
  outGlue : Label
  /-- **The defect is unexpressible.**  Two ports on one face cannot be
  written. -/
  dirs_ne : inDir ≠ outDir

namespace SerialPorts

variable [DecidableEq (Tile.Geometry.Direction d)]

/-- The tile of a serial port pair.  An explicit conditional, so no face is
shadowed by an earlier entry with the same direction. -/
def tile (P : SerialPorts d Label) : TileType d (GluePort Label) :=
  fun e => if e = P.inDir then some P.inGlue
    else if e = P.outDir then some P.outGlue else none

@[simp] theorem tile_inDir (P : SerialPorts d Label) :
    P.tile P.inDir = some P.inGlue := by
  simp [tile]

/-- **The outgoing face is visible.**  This is the theorem that fails for a
shadowed row, and it holds here because `dirs_ne` is available to discharge the
first branch. -/
@[simp] theorem tile_outDir (P : SerialPorts d Label) :
    P.tile P.outDir = some P.outGlue := by
  simp [tile, Ne.symm P.dirs_ne]

/-- Every other face is blank. -/
theorem tile_other (P : SerialPorts d Label) {e : Tile.Geometry.Direction d}
    (hin : e ≠ P.inDir) (hout : e ≠ P.outDir) : P.tile e = none := by
  simp [tile, hin, hout]

/-- So a serial tile shows exactly two faces, and they are the declared ones. -/
theorem tile_eq_none_iff (P : SerialPorts d Label) (e : Tile.Geometry.Direction d) :
    P.tile e = none ↔ e ≠ P.inDir ∧ e ≠ P.outDir := by
  constructor
  · intro h
    refine ⟨fun hin => ?_, fun hout => ?_⟩
    · rw [hin, tile_inDir] at h; simp at h
    · rw [hout, tile_outDir] at h; simp at h
  · rintro ⟨hin, hout⟩
    exact tile_other P hin hout

/-- **Both declared faces really carry their declared glue.**  Contrast with a
first-match-wins row, where the second entry may carry nothing at all: there the
corresponding statement is false, and `ERRATA` F2 is what that costs. -/
theorem tile_declared (P : SerialPorts d Label) :
    P.tile P.inDir = some P.inGlue ∧ P.tile P.outDir = some P.outGlue :=
  ⟨tile_inDir P, tile_outDir P⟩

/-! ## What the tile does not determine -/

/-- The same two ports read from the other end. -/
def swap (P : SerialPorts d Label) : SerialPorts d Label where
  inDir := P.outDir
  outDir := P.inDir
  inGlue := P.outGlue
  outGlue := P.inGlue
  dirs_ne := Ne.symm P.dirs_ne

/-- **A serial tile is unoriented.**  Reading the ports from the other end gives
the same tile, so nothing in the inventory says which face is the entrance.
A route is oriented by which glue is exposed where in the assembly, never by the
tile alone — any proof that a route is forced has to argue from the
configuration. -/
theorem tile_swap (P : SerialPorts d Label) : P.swap.tile = P.tile := by
  funext e
  by_cases hin : e = P.inDir
  · subst hin
    simp [tile, swap, P.dirs_ne]
  · by_cases hout : e = P.outDir
    · subst hout
      simp [tile, swap, hin]
    · simp [tile, swap, hin, hout]

omit [DecidableEq (Tile.Geometry.Direction d)] in
/-- Swapping twice is the identity, so the ambiguity is exactly of order two. -/
@[simp] theorem swap_swap (P : SerialPorts d Label) : P.swap.swap = P := rfl

/-! ## Recovering the ports

A serial tile determines its two faces, and determines the glue on each; what it
leaves open is only which of the two is called the entrance. -/

/-- The two live faces are recoverable. -/
theorem live_faces (P : SerialPorts d Label) (e : Tile.Geometry.Direction d) :
    P.tile e ≠ none ↔ (e = P.inDir ∨ e = P.outDir) := by
  rw [Ne, tile_eq_none_iff]
  constructor
  · intro h
    by_contra hcon
    exact h ⟨fun hin => hcon (Or.inl hin), fun hout => hcon (Or.inr hout)⟩
  · rintro (rfl | rfl) hcon
    · exact hcon.1 rfl
    · exact hcon.2 rfl

/-- **Equal tiles have the same live faces**, whatever names their ports were
given. -/
theorem live_faces_congr {P Q : SerialPorts d Label} (h : P.tile = Q.tile)
    (e : Tile.Geometry.Direction d) :
    (e = P.inDir ∨ e = P.outDir) ↔ (e = Q.inDir ∨ e = Q.outDir) := by
  rw [← live_faces, ← live_faces, h]

/-- **And the glue on each live face agrees.**  Together with `tile_swap` this
is the complete account: the tile fixes the labelled pair of faces, and nothing
more. -/
theorem glue_congr {P Q : SerialPorts d Label} (h : P.tile = Q.tile)
    (e : Tile.Geometry.Direction d) : P.tile e = Q.tile e := by
  rw [h]

end SerialPorts
end Gadgets
end Tile

/-! # Port specifications with any number of live faces

A route tile has two ports.  A tile that deposits a blocker as it passes has
three: the one it arrives through, the one it leaves by, and the one publishing
the deposit's glue.  Rather than a record per arity, the general object is a
list of `(direction, glue)` pairs whose **directions are pairwise distinct**.

That single condition is the whole repair of `ERRATA` F2.  With it, reading the
list first-match-wins is safe, because there is no second match to lose to — so
the existing lookup discipline is not wrong in itself, it was wrong only in
being unguarded.  `PortSpec` carries the guard as data, and `ports_nodup_check`
is the decidable form, so an existing face row can be audited rather than
rewritten. -/

namespace Tile
namespace Gadgets

open Tile.ATAM

/-- A tile's live faces: a list of directed glues whose directions are
pairwise distinct. -/
structure PortSpec (d : ℕ) (Label : Type*) where
  /-- The declared faces. -/
  ports : List (Tile.Geometry.Direction d × Label)
  /-- **No direction is declared twice.**  This is the field whose absence
  produced `ERRATA` F2. -/
  nodup : (ports.map Prod.fst).Nodup

namespace PortSpec

variable {d : ℕ} {Label : Type*} [DecidableEq (Tile.Geometry.Direction d)]

/-- The tile of a port specification, by the same first-match lookup the
protocol uses — safe here because `nodup` says there is no second match. -/
def tile (P : PortSpec d Label) : TileType d (GluePort Label) :=
  fun e => (P.ports.find? fun entry => entry.1 = e).map Prod.snd

/-- The list-level fact behind visibility: with distinct directions, the first
match for a declared direction is that declaration. -/
theorem find?_map_snd_of_mem
    {ports : List (Tile.Geometry.Direction d × Label)}
    (hnd : (ports.map Prod.fst).Nodup)
    {e : Tile.Geometry.Direction d} {g : Label} (h : (e, g) ∈ ports) :
    (ports.find? fun entry => entry.1 = e).map Prod.snd = some g := by
  induction ports with
  | nil => exact absurd h (by simp)
  | cons entry rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h with heq | hmem
      · subst heq
        simp
      · have hne : entry.1 ≠ e := by
          intro hfst
          refine hnd.1 ?_
          rw [hfst]
          exact List.mem_map.mpr ⟨(e, g), hmem, rfl⟩
        rw [List.find?_cons_of_neg (by simpa using hne)]
        exact ih hnd.2 hmem

/-- **Every declared face is visible.**  This is the statement that fails for an
unguarded row, and `nodup` is exactly what it needs. -/
theorem tile_of_mem (P : PortSpec d Label) {e : Tile.Geometry.Direction d}
    {g : Label} (h : (e, g) ∈ P.ports) : P.tile e = some g :=
  find?_map_snd_of_mem P.nodup h

/-- Every visible face comes from its unique declared port row. -/
theorem mem_of_tile_eq_some (P : PortSpec d Label)
    {e : Tile.Geometry.Direction d} {g : Label}
    (h : P.tile e = some g) : (e, g) ∈ P.ports := by
  unfold tile at h
  cases hfind : P.ports.find? (fun entry => entry.1 = e) with
  | none => simp [hfind] at h
  | some entry =>
      have hmem : entry ∈ P.ports := List.mem_of_find?_eq_some hfind
      have hfst : entry.1 = e := by
        have hfound := List.find?_some hfind
        simpa using hfound
      have hsnd : entry.2 = g := by
        simpa [hfind] using h
      rcases entry with ⟨direction, label⟩
      change direction = e at hfst
      change label = g at hsnd
      subst direction
      subst label
      exact hmem

/-- An undeclared direction is blank. -/
theorem tile_eq_none (P : PortSpec d Label) {e : Tile.Geometry.Direction d}
    (h : ∀ g, (e, g) ∉ P.ports) : P.tile e = none := by
  rw [tile, List.find?_eq_none.mpr, Option.map_none]
  rintro ⟨e', g'⟩ hmem hfst
  simp only [decide_eq_true_eq] at hfst
  subst hfst
  exact h g' hmem

/-- The decidable guard, so an existing face row can be audited without being
rewritten. -/
def portsNodupCheck [DecidableEq Label]
    (ports : List (Tile.Geometry.Direction d × Label)) : Bool :=
  decide ((ports.map Prod.fst).Nodup)

theorem portsNodupCheck_iff [DecidableEq Label]
    (ports : List (Tile.Geometry.Direction d × Label)) :
    portsNodupCheck ports = true ↔ (ports.map Prod.fst).Nodup :=
  decide_eq_true_iff

end PortSpec
end Gadgets
end Tile
