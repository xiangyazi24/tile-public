/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.ProgramLive

/-!
# Outside the program, nothing changed

A production of the programmed system agrees with a production of the base
system at every cell the program does not occupy.  Everything already proved
about what the base system puts at such a cell therefore transfers verbatim:
"this cell is empty or holds that tile" is the shape most of the located laws
take, and it needs no reproving once the cell is known to lie outside the
scaffold and the socket.

Inside the program the value is fixed by the seed, which the previous files
already recorded.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

namespace ProgramSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label} (P : ProgramSeed S)

/-- **Outside the program, a production of the programmed system is a
production of the base system.** -/
theorem projection_outside {B : P.system.State}
    (hB : P.system.FiniteProduces P.system.seedState B) :
    ∃ A : S.State, S.FiniteProduces S.seedState A ∧
      ∀ p, P.scaf.extra p = none → P.sock.patch p = none → B.1 p = A.1 p := by
  obtain ⟨A, hA, hBA⟩ := P.projection hB
  refine ⟨A, hA, fun p h1 h2 => ?_⟩
  rw [hBA, overlay_of_none h1, overlay_of_none h2]

/-- **A located law transfers.**  If in every production of the base system a
cell is empty or holds one designated tile, the same holds of the programmed
system, provided the program does not occupy that cell. -/
theorem located_transfer {c : Geometry.Position d} {t : TileType d (GluePort Label)}
    (hloc : ∀ A : S.State, S.FiniteProduces S.seedState A →
      A.1 c = none ∨ A.1 c = some t)
    (h1 : P.scaf.extra c = none) (h2 : P.sock.patch c = none)
    {B : P.system.State} (hB : P.system.FiniteProduces P.system.seedState B) :
    B.1 c = none ∨ B.1 c = some t := by
  obtain ⟨A, hA, hval⟩ := P.projection_outside hB
  rw [hval c h1 h2]
  exact hloc A hA

/-- A cell the base system never occupies is never occupied by the programmed
system either, unless the program itself put something there. -/
theorem vacant_transfer {c : Geometry.Position d}
    (hvac : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1 c = none)
    (h1 : P.scaf.extra c = none) (h2 : P.sock.patch c = none)
    {B : P.system.State} (hB : P.system.FiniteProduces P.system.seedState B) :
    B.1 c = none := by
  obtain ⟨A, hA, hval⟩ := P.projection_outside hB
  rw [hval c h1 h2]
  exact hvac A hA

/-- Under a finite base bound the located law holds of every producible state. -/
theorem located_transfer_of_producible {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {c : Geometry.Position d} {t : TileType d (GluePort Label)}
    (hloc : ∀ A : S.State, S.FiniteProduces S.seedState A →
      A.1 c = none ∨ A.1 c = some t)
    (h1 : P.scaf.extra c = none) (h2 : P.sock.patch c = none)
    {B : P.system.State} (hB : P.system.Producible B) :
    B.1 c = none ∨ B.1 c = some t :=
  P.located_transfer hloc h1 h2 (P.finiteProduces_of_bounded hF hbound hB)

end ProgramSeed
end System
end ATAM
end Tile

namespace Tile.ATAM.System.ProgramSeed
#print axioms projection_outside
#print axioms located_transfer
#print axioms vacant_transfer
#print axioms located_transfer_of_producible
end Tile.ATAM.System.ProgramSeed
