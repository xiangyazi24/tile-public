/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.BlockEnvelope

/-!
# Primitive recursion of the block envelope and the realization test

`envC_primrec`: the envelope is primitive recursive in the block side and the
target seed.  `accept_primrec`: the realization test is primitive recursive in
the target code and the placement list, for any primitive recursive block side
and rank decoder.  Platform symbols enter only through the finite function on
capped ids (`Primrec.dom_finite`).
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace BlockEnvelope

open ATAM Geometry SeedListReplay IntPrimrec BoundedLengthSearch

universe v

noncomputable section

theorem positionCode_coords_primrec : Primrec PositionCode.coords := by
  have h : Primrec PositionCode.equivList := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact h

theorem codeSeed_primrec : Primrec (fun code : CanonicalTargetCode 2 => code.seed) := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hdata))

theorem code2_primrec : Primrec code2 :=
  (Primrec.list_cons.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0))
    (Primrec.list_cons.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 1))
      (Primrec.const []))).of_eq fun _ => rfl

theorem embedC_primrec : Primrec embedC :=
  (Primrec.list_cons.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0))
    (Primrec.list_cons.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 1))
      (Primrec.const [0]))).of_eq fun _ => rfl

theorem shiftC_primrec : Primrec (fun x : List ℤ × Direction 3 => shiftC x.1 x.2) := by
  have h : Primrec (fun x : List ℤ × Direction 3 =>
      List.ofFn fun i : Fin 3 => x.2.step i + x.1.getD i 0) := by
    refine Primrec.list_ofFn fun i => ?_
    exact add_primrec.comp ((Primrec.dom_finite fun e : Direction 3 => e.step i).comp
      Primrec.snd) ((Primrec.list_getD 0).comp Primrec.fst (Primrec.const _))
  exact h.of_eq fun _ => rfl

theorem blocksC_primrec : Primrec blocksC := by
  have he : Primrec (fun e : PositionCode × ℕ => embedC e.1.coords) :=
    embedC_primrec.comp (positionCode_coords_primrec.comp Primrec.fst)
  have hsh : Primrec₂ (fun (y : List (PositionCode × ℕ) × (PositionCode × ℕ))
      (dir : Direction 3) => shiftC (embedC y.2.1.coords) dir) :=
    (shiftC_primrec.comp (Primrec.pair (he.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd)).to₂
  have hblk : Primrec₂ (fun (_ : List (PositionCode × ℕ)) (e : PositionCode × ℕ) =>
      embedC e.1.coords :: (dirs 3).map (shiftC (embedC e.1.coords))) :=
    (Primrec.list_cons.comp (he.comp Primrec.snd)
      ((Primrec.list_map (Primrec.const (dirs 3)) hsh).of_eq fun _ => rfl)).to₂
  exact (Primrec.list_cons.comp (Primrec.const [0, 0, 0])
    (Primrec.list_flatMap Primrec.id hblk)).of_eq fun _ => rfl

theorem cellC_primrec : Primrec (fun x : ℕ × List ℤ × ℕ => cellC x.1 x.2.1 x.2.2) := by
  have h : Primrec (fun x : ℕ × List ℤ × ℕ => List.ofFn fun i : Fin 3 =>
      (x.1 : ℤ) * x.2.1.getD i 0 + ((x.2.2 / x.1 ^ (i : ℕ) % x.1 : ℕ) : ℤ)) := by
    refine Primrec.list_ofFn fun i => ?_
    exact add_primrec.comp
      (mul_primrec.comp (natCast_primrec.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd) (Primrec.const _)))
      (natCast_primrec.comp (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd)
          (nat_pow_primrec.comp Primrec.fst (Primrec.const _))) Primrec.fst))
  exact h.of_eq fun _ => rfl

theorem envC_primrec :
    Primrec (fun x : ℕ × List (PositionCode × ℕ) => envC x.1 x.2) := by
  have hcell : Primrec₂ (fun (y : (ℕ × List (PositionCode × ℕ)) × List ℤ) (k : ℕ) =>
      cellC y.1.1 y.2 k) :=
    (cellC_primrec.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  have hcells : Primrec₂ (fun (x : ℕ × List (PositionCode × ℕ)) (b : List ℤ) =>
      (List.range (x.1 ^ 3)).map (cellC x.1 b)) :=
    ((Primrec.list_map (Primrec.list_range.comp
      (nat_pow_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 3))) hcell).of_eq
        fun _ => rfl).to₂
  exact (Primrec.list_flatMap (blocksC_primrec.comp Primrec.snd) hcells).of_eq fun _ => rfl

theorem seedIdAt_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × List ℤ => seedIdAt x.1 x.2) := by
  have hsame : Primrec₂ (fun (x : CanonicalTargetCode 2 × List ℤ) (e : PositionCode × ℕ) =>
      samePos 2 ⟨e.1.coords, 0⟩ ⟨x.2, 0⟩) :=
    ((samePos_primrec 2).comp (Primrec.pair
      (mk_primrec.comp (positionCode_coords_primrec.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const 0))
      (mk_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)))).to₂
  have hstep : Primrec₂ (fun (x : CanonicalTargetCode 2 × List ℤ)
      (q : (PositionCode × ℕ) × Option (PositionCode × ℕ)) =>
      bif samePos 2 ⟨q.1.1.coords, 0⟩ ⟨x.2, 0⟩ then some q.1 else q.2) :=
    (Primrec.cond (hsame.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  have hfind := Primrec.list_foldr (f := fun x : CanonicalTargetCode 2 × List ℤ => x.1.seed)
    (g := fun _ => none) (codeSeed_primrec.comp Primrec.fst) (Primrec.const _) hstep
  have h := Primrec.option_map hfind (Primrec.snd.comp Primrec.snd).to₂
  refine h.of_eq fun x => ?_
  unfold seedIdAt
  rw [find?_eq_foldr]

variable {Label : Type v} [DecidableEq Label] {platform : TilePlatform 3 Label}

theorem symF_primrec (index : PlatformTileIndex platform) : Primrec (symF index) := by
  have hg := Primrec.dom_finite fun y : Option (Fin (index.tileCount + 1)) =>
    symF index (y.map Fin.val)
  have hcap : Primrec (fun o : Option ℕ => o.map (capId index)) :=
    Primrec.option_map Primrec.id ((capId_primrec index).comp Primrec.snd).to₂
  refine (hg.comp hcap).of_eq fun o => ?_
  cases o with
  | none => rfl
  | some t =>
      simp only [Option.map_some, symF]
      rw [decodeTileId_capId]

theorem symL_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : List SeedPlacementCode × List ℤ => symL index x.1 x.2) := by
  have hlook : Primrec (fun x : List SeedPlacementCode × List ℤ =>
      lookupAt 3 x.1 ⟨x.2, 0⟩) :=
    (lookupAt_primrec 3).comp (Primrec.pair Primrec.fst
      (mk_primrec.comp Primrec.snd (Primrec.const 0)))
  have h := (symF_primrec index).comp
    (Primrec.option_map hlook (tileId_primrec.comp Primrec.snd).to₂)
  exact h.of_eq fun _ => rfl

theorem rankL_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : ℕ × List SeedPlacementCode × List ℤ => rankL index x.1 x.2.1 x.2.2) := by
  have hh : Primrec₂ (fun (x : ℕ × List SeedPlacementCode × List ℤ) (p : ℕ × ℕ) =>
      p.2 + symL index x.2.1 (cellC x.1 x.2.2 p.1) * (index.tileCount + 1) ^ p.1) :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_mul.comp
        ((symL_primrec index).comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (cellC_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.fst.comp Primrec.snd))))))
        (nat_pow_primrec.comp (Primrec.const _) (Primrec.fst.comp Primrec.snd)))).to₂
  have h := Primrec.nat_rec' (f := fun x : ℕ × List SeedPlacementCode × List ℤ => x.1 ^ 3)
    (g := fun _ => 0) (nat_pow_primrec.comp Primrec.fst (Primrec.const 3)) (Primrec.const 0) hh
  exact h.of_eq fun _ => rfl

/-- **The realization test is primitive recursive.** -/
theorem accept_primrec (index : PlatformTileIndex platform)
    {mF : CanonicalTargetCode 2 → ℕ} {rowF : CanonicalTargetCode 2 → ℕ → Option ℕ}
    (hm : Primrec mF) (hrow : Primrec (fun x : CanonicalTargetCode 2 × ℕ => rowF x.1 x.2)) :
    Primrec (fun x : CanonicalTargetCode 2 × List SeedPlacementCode =>
      accept index (mF x.1) (rowF x.1) x.1 x.2) := by
  -- the per-target check, at y = (x, q)
  have hP : Primrec (fun y : (CanonicalTargetCode 2 × List SeedPlacementCode) × List ℤ =>
      decide (rowF y.1.1 (rankL index (mF y.1.1) y.1.2 (embedC y.2)) = seedIdAt y.1.1 y.2)) :=
    Primrec.eq.decide.comp
      (hrow.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        ((rankL_primrec index).comp (Primrec.pair (hm.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) (embedC_primrec.comp Primrec.snd))))))
      (seedIdAt_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hT : Primrec (fun x : CanonicalTargetCode 2 × List SeedPlacementCode =>
      targetsC x.1.seed) :=
    (Primrec.list_map (blocksC_primrec.comp (codeSeed_primrec.comp Primrec.fst))
      (code2_primrec.comp Primrec.snd).to₂).of_eq fun _ => rfl
  have hstep1 : Primrec₂ (fun (x : CanonicalTargetCode 2 × List SeedPlacementCode)
      (p : List ℤ × Bool) =>
      decide (rowF x.1 (rankL index (mF x.1) x.2 (embedC p.1)) = seedIdAt x.1 p.1) && p.2) :=
    (Primrec.and.comp (hP.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  have h1 := Primrec.list_foldr hT (Primrec.const true) hstep1
  -- the envelope check, at y = (x, e) and z = ((x, e), cell)
  have hE : Primrec (fun x : CanonicalTargetCode 2 × List SeedPlacementCode =>
      envC (mF x.1) x.1.seed) :=
    envC_primrec.comp (Primrec.pair (hm.comp Primrec.fst) (codeSeed_primrec.comp Primrec.fst))
  have hcodeE : Primrec (fun e : SeedPlacementCode => List.ofFn fun i : Fin 3 =>
      e.coords.getD i 0) :=
    Primrec.list_ofFn fun i => (Primrec.list_getD 0).comp coords_primrec (Primrec.const _)
  have hstep2 : Primrec₂ (fun (y : (CanonicalTargetCode 2 × List SeedPlacementCode) ×
      SeedPlacementCode) (p : List ℤ × Bool) =>
      decide (p.1 = List.ofFn fun i : Fin 3 => y.2.coords.getD i 0) || p.2) :=
    (Primrec.or.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd)
      (hcodeE.comp (Primrec.snd.comp Primrec.fst))) (Primrec.snd.comp Primrec.snd)).to₂
  have hany := Primrec.list_foldr (hE.comp Primrec.fst) (Primrec.const false) hstep2
  have hstep3 : Primrec₂ (fun (x : CanonicalTargetCode 2 × List SeedPlacementCode)
      (p : SeedPlacementCode × Bool) =>
      (envC (mF x.1) x.1.seed).foldr (fun c acc =>
        decide (c = List.ofFn fun i : Fin 3 => p.1.coords.getD i 0) || acc) false && p.2) :=
    (Primrec.and.comp (hany.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  have h2 := Primrec.list_foldr Primrec.snd (Primrec.const true) hstep3
  refine (Primrec.and.comp h1 h2).of_eq fun x => ?_
  unfold accept
  simp only [all_eq_foldr, any_eq_foldr]

#print axioms envC_primrec
#print axioms accept_primrec

end

end BlockEnvelope
end Simulation
end Tile
