/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5TProbeUnionGrammar
public import Tile.Section4.Round3.P5TRouteProbeDecoder
public import Tile.Section4.Round3.P5TRouteReset
public import Tile.Section4.Round3.P5TOwnBase

@[expose] public section


/-!
# Exact source-union ownership of decoded PROBE receivers

For every successful typed PROBE decoder query, the receiver fibre in either
physical frame-zero source is exactly the fibre in its repaired station
component. The only possible foreign owners are the retained reset and seal
families (`P5TOwnBase`). Reset-start labels are never decoded; all
reset/seal launches expose `lo ... HEAD 3` on `zp`, while the station decoder
receives that label only on `zm`.

The decoder-success premise is an existing intrinsic typed route fact. No
inventory equality, receiver equality, world-shape assumption, stock census,
or terminal-fork repair transport is used here.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TProbeUnion
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3.P5TRouteProbeDecoder (D rface rcv)
open Tile.Section4.Round3.P5TProbeUnionGrammar

/-- A reset-start handoff is outside the station receiver decoder's domain. -/
theorem decoded_resetStart_false (d : Direction 3) (p : Bool) (k : ResetKey)
    (v : PhysicalTile 3 Label) (h : D d (.resetStart p k) = some v) : False := by
  simp [D, rcv] at h

/-- The station's head-level LO receiver is below its producer, not above it. -/
theorem decoded_lo3_zp_false (p : Bool) (s : Q6StructuralProbeState.State)
    (v : PhysicalTile 3 Label) (h : D zp (.north (.lo p s 3)) = some v) : False := by
  simp [D, rface, zp, zm] at h

/-- A reset launch is exposed only on `zp`, including arbitrary serial indices. -/
theorem reset_launch_zp (r : Q6StructuralProbeResetLN.Role) (e : Direction 3) (p : Bool)
    (h : Q6StructuralProbeResetLN.typedFaces r e = some (.launch p)) : e = zp := by
  cases r with
  | serial q ph i =>
      change Q6StructuralProbeResetLN.serialTile q ph i e = some (.launch p) at h
      rw [P5TRouteReset.serial_eq] at h
      change (if e = P5TRouteReset.outFace ph i then
        some (P5TRouteReset.outPort q ph i)
        else if e = P5TRouteReset.inFace ph i then
          some (P5TRouteReset.inPort q ph i) else none) = some (.launch p) at h
      by_cases ho : e = P5TRouteReset.outFace ph i
      · rw [if_pos ho] at h
        have hp := Option.some.inj h
        change (if i.val + 1 < (Q6StructuralProbeResetLN.points ph).length then
          Q6StructuralProbeResetLN.Port.edge q ph i.val
          else Q6StructuralProbeResetLN.finalPort q ph) = .launch p at hp
        by_cases hn : i.val + 1 < (Q6StructuralProbeResetLN.points ph).length
        · rw [if_pos hn] at hp
          cases hp
        · rw [if_neg hn] at hp
          have hph : ph = .head := by
            cases ph <;> simp only [Q6StructuralProbeResetLN.finalPort] at hp
            all_goals first | rfl | cases hp
          subst hph
          simpa only [P5TRouteReset.outFace, dif_neg hn,
            Q6StructuralProbeResetLN.finalDirection] using ho
      · rw [if_neg ho] at h
        by_cases hi : e = P5TRouteReset.inFace ph i
        · rw [if_pos hi] at h
          have hp := Option.some.inj h
          change (if i.val = 0 then Q6StructuralProbeResetLN.firstPort q ph
            else Q6StructuralProbeResetLN.Port.edge q ph (i.val - 1)) = .launch p at hp
          by_cases hz : i.val = 0
          · rw [if_pos hz] at hp
            cases ph <;> simp only [Q6StructuralProbeResetLN.firstPort] at hp <;> cases hp
          · rw [if_neg hz] at hp
            cases hp
        · rw [if_neg hi] at h
          cases h
  | fork q first =>
      simp only [Q6StructuralProbeResetLN.typedFaces, Q6StructuralProbeResetLN.forkTile] at h
      split_ifs at h <;> cases h
  | guard => cases h

/-- No complete reset-family tile answers a successful typed station query.
The retained physical reset is a subfamily, so this also excludes every
retained reset receiver without inspecting its keep predicate. -/
theorem reset_no_decoded_face (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hdec : D d l = some v) (x : PhysicalTile 3 String)
    (hx : x ∈ Q6StructuralProbeResetLN.family.stock)
    (hface : x d = some (labelSpell l)) : False := by
  obtain ⟨r, hr⟩ := (Q6StructuralProbeResetLN.mem_stock_iff x).mp hx
  subst hr
  change (Q6StructuralProbeResetLN.typedFaces r d).map Q6StructuralProbeResetLN.spell =
    some (labelSpell l) at hface
  obtain ⟨g, hg, hspell⟩ := Option.map_eq_some_iff.mp hface
  rcases spell_eq_probe_cases g l hspell with
    ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
  · exact decoded_resetStart_false d p .continueKey v hdec
  · exact decoded_resetStart_false d p .terminalKey v hdec
  · have hd := reset_launch_zp r d p hg
    subst hd
    exact decoded_lo3_zp_false (!p) .head v hdec

/-- In the actual Z10B source, every decoded PROBE query has exactly the
receiver fibre of the repaired station component. Reset and seal aliases
are eliminated by their actual face directions. -/
theorem base_fibre_eq_station (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hdec : D d l = some v) :
    Z10BStructural.base.fibre d (some (labelSpell l)) =
      Z10BStructuralProbe.stationFamily.fibre d (some (labelSpell l)) := by
  ext x
  constructor
  · intro hx
    have hface := (Family.mem_fibre.mp hx).2
    rcases P5TOwnBase.base_fibre_mem d (labelSpell l)
        (P5TOwnClass.probe_headIn l) x hx with hs | hr | ⟨_, hd, hl⟩
    · exact Family.mem_fibre.mpr ⟨hs, hface⟩
    · exact False.elim (reset_no_decoded_face d l v hdec x
        (Z10BStructuralProbe.reset_stock_subset hr) hface)
    · have hlabel : l = .north (.lo false .head 3) :=
        P5TSpellReflect.labelSpell_injective hl
      subst hlabel
      subst hd
      exact False.elim (decoded_lo3_zp_false false .head v hdec)
  · intro hx
    obtain ⟨hs, hface⟩ := Family.mem_fibre.mp hx
    refine Family.mem_fibre.mpr ⟨?_, hface⟩
    apply (Z10BStructural.mem_base_stock x).mpr
    right; right
    apply (Z10BStructuralCore.mem_core_stock x).mpr
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs))))

/-- The same exact receiver reduction holds in the actual structural Q6E
source, whose seal launch has odd parity. -/
theorem q6e_fibre_eq_station (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hdec : D d l = some v) :
    R5Q6Lo3Q6EStructural.sourceBase.fibre d (some (labelSpell l)) =
      Z10BStructuralProbe.stationFamily.fibre d (some (labelSpell l)) := by
  ext x
  constructor
  · intro hx
    have hface := (Family.mem_fibre.mp hx).2
    rcases P5TOwnBase.q6e_fibre_mem d (labelSpell l)
        (P5TOwnClass.probe_headIn l) x hx with hs | hr | ⟨_, hd, hl⟩
    · exact Family.mem_fibre.mpr ⟨hs, hface⟩
    · exact False.elim (reset_no_decoded_face d l v hdec x
        (Z10BStructuralProbe.reset_stock_subset hr) hface)
    · have hlabel : l = .north (.lo true .head 3) :=
        P5TSpellReflect.labelSpell_injective hl
      subst hlabel
      subst hd
      exact False.elim (decoded_lo3_zp_false true .head v hdec)
  · intro hx
    obtain ⟨hs, hface⟩ := Family.mem_fibre.mp hx
    refine Family.mem_fibre.mpr ⟨?_, hface⟩
    exact (Q6eTypedFamily.mem_base_stock x).mpr (Or.inr (Or.inr (Or.inl hs)))

end Tile.Section4.Round3.P5TProbeUnion
#print axioms Tile.Section4.Round3.P5TProbeUnion.base_fibre_eq_station
#print axioms Tile.Section4.Round3.P5TProbeUnion.q6e_fibre_eq_station
#check @Tile.Section4.Round3.P5TProbeUnion.base_fibre_eq_station
#check @Tile.Section4.Round3.P5TProbeUnion.q6e_fibre_eq_station
