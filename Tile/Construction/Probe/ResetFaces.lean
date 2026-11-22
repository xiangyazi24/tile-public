/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.TailRouteReset

@[expose] public section


/-!
# Typed PROBE reset roles: one designated input, every other face the port's send face

The PROBE reset (`Tile.Construction.Prefix.ProbeResetLN`: serial phases tail, lower first/middle,
west, head, terminal bridge; two forks; the blank guard) is described by typed ports.  This module
names the designated input face `rIn r` of every role (the serial input `inFace`, `xp` at the forks)
and, for every port, the face `sendFace` on which it is sent (`toward` the next point for a serial
edge, `finalDirection` for a phase-final port, `zm`/`zp` for the fork outputs, `yp` for the
station's reset-start handoff), and proves:

* `face_cases`: every labelled face of a role is its input or the send face of its port;
* `in_face`: every non-guard role carries its input port on `rIn r`;
* `in_ne_launch`: no input face carries the PROBE launch;
* `typed_contact`: two roles carrying one port on facing faces meet at the input of one of them.

Everything is symbolic in the parity, the phase and the index
(`Tile.Construction.Probe.TailRouteReset.serial_eq`); the closed checks are per phase.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Probe.TailRouteReset (outFace outPort inFace inPort serial_eq in_ne_out
  ne_opposite)
open Tile.Construction.Prefix.NativeReturn (toward)
open Tile.Construction.Prefix.ProbeResetLN (Phase Port points producer firstPort finalPort
  finalDirection serialTile forkTile Role typedFaces)

/-- **The designated input face** of a reset role. -/
def rIn : Role → Direction 3
  | .serial _ ph i => inFace ph i
  | .fork _ _ => xp
  | .guard => zm

/-- **The face on which a port is sent.** -/
def sendFace : Port → Direction 3
  | .edge _ ph i =>
      if h : i + 1 < (points ph).length then toward ((points ph)[i]'(by omega)) (points ph)[i + 1]
      else zm
  | .continueIn _ => yp
  | .terminalIn _ => yp
  | .tailFork _ => xm
  | .westIn _ => xm
  | .arrive _ => xm
  | .lower _ _ => zm
  | .upper _ => zp
  | .launch _ => zp
  | .r2 => yp

theorem final_send (q : Bool) (ph : Phase) : sendFace (finalPort q ph) = finalDirection ph := by
  cases ph <;> rfl

/-- **Every labelled face of a reset role is its input or its port's send face.** -/
theorem face_cases (r : Role) (f : Direction 3) (l : Port) (h : typedFaces r f = some l) :
    f = rIn r ∨ f = sendFace l := by
  cases r with
  | serial q ph i =>
      change serialTile q ph i f = some l at h
      rw [serial_eq] at h
      dsimp only at h
      split_ifs at h with h1 h2
      · cases h
        right
        subst h1
        unfold outPort outFace
        by_cases hn : i.val + 1 < (points ph).length
        · simp only [hn, ↓reduceIte, ↓reduceDIte, sendFace]
        · simp only [hn, ↓reduceIte, ↓reduceDIte]
          exact (final_send q ph).symm
      · exact Or.inl h2
  | fork q first =>
      change forkTile q first f = some l at h
      by_cases h1 : f = xp
      · exact Or.inl h1
      · right
        by_cases h2 : f = zm
        · subst h2
          simp only [forkTile, show (zm : Direction 3) ≠ xp by decide, ↓reduceIte,
            Option.some.injEq] at h
          subst h
          rfl
        · by_cases h3 : f = zp
          · subst h3
            simp only [forkTile, show (zp : Direction 3) ≠ xp by decide,
              show (zp : Direction 3) ≠ zm by decide, ↓reduceIte, Option.some.injEq] at h
            subst h
            rfl
          · simp [forkTile, h1, h2, h3] at h
  | guard => cases h

/-- The blank guard is the only role without faces. -/
theorem in_face (r : Role) (hg : r ≠ .guard) : ∃ l, typedFaces r (rIn r) = some l := by
  cases r with
  | serial q ph i =>
      refine ⟨inPort q ph i, ?_⟩
      change serialTile q ph i (inFace ph i) = _
      exact Tile.Construction.Probe.TailRouteReset.serial_in q ph i
  | fork q first =>
      refine ⟨if first then .tailFork q else .arrive q, ?_⟩
      change forkTile q first xp = _
      simp [forkTile]
  | guard => exact absurd rfl hg

/-- No input face carries the PROBE launch. -/
theorem in_ne_launch (r : Role) (q : Bool) : typedFaces r (rIn r) ≠ some (.launch q) := by
  cases r with
  | serial p ph i =>
      change serialTile p ph i (inFace ph i) ≠ _
      rw [Tile.Construction.Probe.TailRouteReset.serial_in]
      unfold inPort
      split_ifs
      · cases ph <;> simp [firstPort]
      · simp
  | fork p first =>
      change forkTile p first xp ≠ _
      cases first <;> simp [forkTile]
  | guard => simp [typedFaces]

/-- **Typed reset contact.** Two reset roles carrying one port on facing faces: the face is
the input of the first, or its opposite is the input of the second. -/
theorem typed_contact {r r' : Role} {e : Direction 3} {l : Port}
    (h1 : typedFaces r e = some l) (h2 : typedFaces r' e.opposite = some l) :
    e = rIn r ∨ e.opposite = rIn r' := by
  rcases face_cases r e l h1 with h | h
  · exact Or.inl h
  · rcases face_cases r' e.opposite l h2 with h' | h'
    · exact Or.inr h'
    · exact absurd (h.trans h'.symm) (ne_opposite e)

end Tile.Construction.Probe.ResetFaces

#print axioms Tile.Construction.Probe.ResetFaces.face_cases
#print axioms Tile.Construction.Probe.ResetFaces.in_face
#print axioms Tile.Construction.Probe.ResetFaces.in_ne_launch
#print axioms Tile.Construction.Probe.ResetFaces.typed_contact
