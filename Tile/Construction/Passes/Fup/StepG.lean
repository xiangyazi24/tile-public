/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4Contact
public import Tile.Construction.Passes.Fup.TypedRows
public import Tile.Construction.Passes.Fup.StockG
import all Tile.Construction.Passes.Fup.G4Contact
import all Tile.Construction.Passes.Fup.G4Faces
import all Tile.Construction.Passes.Fup.G4Rows
import all Tile.Construction.Passes.Fup.G4Codec
import all Tile.Construction.Passes.Fup.TypedFamily
import all Tile.Construction.Passes.Fup.TypedRows
import all Tile.Construction.Passes.Fup.StockG
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.Data.Cast
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.Int.Basic
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Array.Basic
import all Init.Data.Array.DecidableEq
import all Init.GetElem

@[expose] public section

/-!
# The receivers of a pass-`0` face, from the generator

The receivers of a face of stock row `r` are the rows carrying its code on the opposite face
(`Tile.Construction.Passes.Fup.StockG.stockR_toList`, `Tile.Construction.Passes.Fup.G4Faces.recvG`).
For a pass-`0` row `r` whose face `d` carries a non-launch label `γ` received from `d.opposite`,
they are exactly the one template row `r'` carrying `γ` on `d.opposite` (`recvG_step`):

* a later pass shifts every non-launch code by `876 j` and the FAN rows carry codes above `7884`
  (`Tile.Construction.Passes.Fup.G4Rows.codeG_decomp`, `codeG_fan`), so only pass-`0` rows carry the
  code;
* the code of a pass-`0` face is `enc0` of its label plus one, and `enc0` is injective on the labels
  that occur (`Tile.Construction.Passes.Fup.G4Codec.enc0_spec`), so such a row carries `γ` itself;
* a template carrying `γ` on its receiving face is the generator's receiver of `γ` (`tile_of_input`:
  the station receiver `Tile.Construction.Passes.Lift.Lift1J.recv_in`, the route receiver
  `Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in`; the route's reset start is the only route
  tile receiving a station label), and the templates are duplicate-free.

A blank face has no receivers (`recvG_blank`).  No row is evaluated.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StepG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Lift.Lft1Control (written)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)
open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag tag' Ent ents relabel inLab allShapes
    recv_in
  inFace_some recvTile)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR tagR EntR allE inLabR recvR_in recvR inFaceR
    faces_all)
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL dirFL)
open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)
open Tile.Construction.Passes.Fup.G4Codec (enc0 isLaunch enc0_spec)
open Tile.Construction.Passes.Fup.G4Rows (codeG c0 tlab tlab_occ luLab enc0_lu_lt codeG_base
    c0_cases codeG_decomp
  codeG_fan bucketG mem_bucketG bucketG_sorted)
open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq templates0_eq oppI recvG)
open Tile.Construction.Passes.Fup.G4Contact (FaceLaw faceLaw_st faceLaw_rt written_idS faces_idx
    route_entry
  annotate_t opp_ne)
open Tile.Construction.Passes.Fup.Check (idx)
open Tile.Construction.Passes.Fup.StockG (oppI_idx)
open Tile.Construction.Passes.Fup.TypedRows (templates0_nodup)
open Tile.Construction.Passes.Fup.RouteShift (eq_of_mem_iff)

/-! ## Template tiles are generator entries -/

theorem relabel_comp {α β δ : Type} (f : α → β) (g : β → δ) (t : PhysicalTile 3 α) :
    relabel g (relabel f t) = relabel (g ∘ f) t := by
  funext e
  simp only [relabel, Option.map_map]

theorem station_entry (p : Parity) (b : Bool) {u : PhysicalTile 3 FLab}
    (hu : u ∈ stationTiles p b) :
    ∃ g ∈ ents p b (written idS b), u = relabel (stL p b) g.t := by
  unfold stationTiles at hu
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
  have hm2 : m.2 ∈ (ents p b (written idS b)).map Ent.t := by
    rw [written_idS, ents, annotate_t]
    exact List.mem_map_of_mem hm
  obtain ⟨g, hg, hgt⟩ := List.mem_map.mp hm2
  exact ⟨g, hg, by rw [hgt]⟩

theorem route_entry' (p : Parity) {u : PhysicalTile 3 FLab} (hu : u ∈ routeTiles p) :
    ∃ g ∈ allE, u = relabel (rtL p) g.t := by
  unfold routeTiles at hu
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
  obtain ⟨g, hg, hgt⟩ := route_entry m hm
  exact ⟨g, hg, by rw [hgt]⟩

/-- **Every template tile is a station entry or a route entry.** -/
theorem allT_cases {u : PhysicalTile 3 FLab} (hu : u ∈ allT) :
    (∃ (p : Parity) (b : Bool), ∃ g ∈ ents p b (written idS b), u = relabel (stL p b) g.t) ∨
      (∃ p : Parity, ∃ g ∈ allE, u = relabel (rtL p) g.t) := by
  have hP : ∀ p : Parity, u ∈ tilesP p →
      (∃ (p : Parity) (b : Bool), ∃ g ∈ ents p b (written idS b), u = relabel (stL p b) g.t) ∨
        (∃ p : Parity, ∃ g ∈ allE, u = relabel (rtL p) g.t) := fun p h => by
    unfold tilesP at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl ⟨p, false, station_entry p false h⟩
      · exact Or.inl ⟨p, true, station_entry p true (List.mem_filter.mp h).1⟩
    · exact Or.inr ⟨p, route_entry' p h⟩
  unfold allT at hu
  rcases List.mem_append.mp hu with h | h
  · exact hP .even h
  · exact hP .odd h

/-! ## The input of a template tile -/

theorem input_of_law {u : PhysicalTile 3 FLab} {ind e : Direction 3} {γ : FLab} (hF : FaceLaw u ind)
    (he : u e = some γ) (hd : dirFL γ = e) : e = ind := by
  by_contra hne
  have h2 := (hF e γ he).2 hne
  rw [hd] at h2
  exact opp_ne e h2.symm

theorem input_st {p : Parity} {b : Bool} {g : Ent} (hg : g ∈ ents p b (written idS b))
    {e : Direction 3}
    {γ : FLab} (he : relabel (stL p b) g.t e = some γ) (hd : dirFL γ = e) :
    γ = stL p b (inLab g) := by
  have hind := input_of_law (faceLaw_st p b g hg) he hd
  subst hind
  have hin := ((allShapes p b (written idS b)).ent g hg).1
  have h := he
  simp only [relabel, inFace_some hin, Option.map_some, Option.some.injEq] at h
  exact h.symm

theorem input_rt {p : Parity} {g : EntR} (hg : g ∈ allE) {e : Direction 3} {γ : FLab}
    (he : relabel (rtL p) g.t e = some γ) (hd : dirFL γ = e) : γ = rtL p (inLabR g) := by
  have hind := input_of_law (faceLaw_rt p g hg) he hd
  subst hind
  have h := he
  simp only [relabel, inFaceR g (faces_all g hg).1, Option.map_some, Option.some.injEq] at h
  exact h.symm

/-! ## The receiving tile of a label is unique -/

/-- The parity of a reader label. -/
def rdrPar : FLab → Option Parity
  | .inl (.rdr p _ _) => some p
  | _ => none

/-- A reset label (the station's output to its return route). -/
def isResetL : FLab → Bool
  | .inl (.rdr _ _ .reset) => true
  | _ => false

theorem rtL_reset (p : Parity) : rtL p .resetStart = .inl (tag p idS false .reset) := by
  unfold rtL
  rw [if_pos rfl]

theorem rtL_ne (p : Parity) (l : LR) (hl : l ≠ .resetStart) : rtL p l = .inr (tagR p .D l) := by
  unfold rtL
  rw [if_neg hl]

theorem rtL_inj {p p' : Parity} {l l' : LR} (h : rtL p l = rtL p' l') : p = p' ∧ l = l' := by
  by_cases hl : l = .resetStart <;> by_cases hl' : l' = .resetStart
  · subst hl
    subst hl'
    have h2 := congrArg rdrPar h
    rw [rtL_reset, rtL_reset] at h2
    exact ⟨Option.some.inj h2, rfl⟩
  · subst hl
    rw [rtL_reset, rtL_ne p' l' hl'] at h
    cases h
  · subst hl'
    rw [rtL_ne p l hl, rtL_reset] at h
    cases h
  · rw [rtL_ne p l hl, rtL_ne p' l' hl'] at h
    have h2 := Sum.inr.inj h
    exact ⟨congrArg Prod.fst h2, congrArg (fun x : GR => x.2.2) h2⟩

/-- No station tile receives a reset label (one check per station). -/
def noResetInB (p : Parity) (b : Bool) : Bool :=
  (ents p b (written idS b)).all fun g => !isResetL (stL p b (inLab g))

theorem noResetIn (p : Parity) (b : Bool) : noResetInB p b = true := by
  cases p <;> cases b <;> decide +kernel

theorem st_not_reset {p : Parity} {b : Bool} {g : Ent} (hg : g ∈ ents p b (written idS b)) :
    isResetL (stL p b (inLab g)) = false := by
  have h := List.all_eq_true.mp (noResetIn p b) g hg
  simpa using h

/-- **Two template tiles receiving the same label from the same face are equal.** -/
theorem tile_of_input {u₁ u₂ : PhysicalTile 3 FLab} (h₁ : u₁ ∈ allT) (h₂ : u₂ ∈ allT)
    {e : Direction 3}
    {γ : FLab} (hu₁ : u₁ e = some γ) (hu₂ : u₂ e = some γ) (hd : dirFL γ = e) : u₁ = u₂ := by
  rcases allT_cases h₁ with ⟨p₁, b₁, g₁, hg₁, rfl⟩ | ⟨p₁, g₁, hg₁, rfl⟩ <;>
    rcases allT_cases h₂ with ⟨p₂, b₂, g₂, hg₂, rfl⟩ | ⟨p₂, g₂, hg₂, rfl⟩
  · -- station, station
    have e₁ := input_st hg₁ hu₁ hd
    have e₂ := input_st hg₂ hu₂ hd
    have hlab : tag p₁ idS b₁ (inLab g₁) = tag p₂ idS b₂ (inLab g₂) :=
        Sum.inl.inj (e₁.symm.trans e₂)
    have r₁ := (recv_in p₁ idS b₁ (allShapes p₁ b₁ (written idS b₁)) g₁ hg₁).1
    have r₂ := (recv_in p₂ idS b₂ (allShapes p₂ b₂ (written idS b₂)) g₂ hg₂).1
    rw [hlab, r₂] at r₁
    have ht := Option.some.inj r₁
    show relabel (Sum.inl ∘ tag p₁ idS b₁) g₁.t = relabel (Sum.inl ∘ tag p₂ idS b₂) g₂.t
    rw [← relabel_comp, ← relabel_comp, ht]
  · -- station, route
    have e₁ := input_st hg₁ hu₁ hd
    have e₂ := input_rt hg₂ hu₂ hd
    have hr := st_not_reset hg₁
    rw [← e₁, e₂] at hr
    by_cases hl : inLabR g₂ = .resetStart
    · rw [hl, rtL_reset] at hr
      cases hr
    · have h := e₁.symm.trans e₂
      rw [rtL_ne p₂ _ hl] at h
      cases h
  · -- route, station
    have e₁ := input_rt hg₁ hu₁ hd
    have e₂ := input_st hg₂ hu₂ hd
    have hr := st_not_reset hg₂
    rw [← e₂, e₁] at hr
    by_cases hl : inLabR g₁ = .resetStart
    · rw [hl, rtL_reset] at hr
      cases hr
    · have h := e₂.symm.trans e₁
      rw [rtL_ne p₁ _ hl] at h
      cases h
  · -- route, route
    have e₁ := input_rt hg₁ hu₁ hd
    have e₂ := input_rt hg₂ hu₂ hd
    obtain ⟨hp, hl⟩ := rtL_inj (e₁.symm.trans e₂)
    subst hp
    have r₁ := (recvR_in p₁ .D g₁ hg₁).1
    have r₂ := (recvR_in p₁ .D g₂ hg₂).1
    rw [hl, r₂] at r₁
    have ht := Option.some.inj r₁
    have hc : ∀ g : EntR, relabel (rtL p₁) g.t =
        relabel (fun r : GR => rtL r.1 r.2.2) (relabel (tagR p₁ .D) g.t) := fun g => by
      rw [relabel_comp]
      rfl
    rw [hc g₁, hc g₂, ht]

/-- **A template row is determined by the label on its receiving face.** -/
theorem row_of_input {s s' : ℕ} (hs : s < 876) (hs' : s' < 876) {e : Direction 3} {γ : FLab}
    (h : tlab s (idx e) = some γ) (h' : tlab s' (idx e) = some γ) (hd : dirFL γ = e) : s = s' := by
  have hl : s < allT.length := by rw [allT_length]; exact hs
  have hl' : s' < allT.length := by rw [allT_length]; exact hs'
  rw [tlab_eq s _ hl, faces_idx] at h
  rw [tlab_eq s' _ hl', faces_idx] at h'
  have heq := tile_of_input (List.getElem_mem hl) (List.getElem_mem hl') h h' hd
  have hnd : allT.Nodup := by
    have h0 := templates0_nodup
    rw [templates0_eq] at h0
    exact h0.of_map faces
  have hpw := List.pairwise_iff_getElem.mp hnd
  rcases Nat.lt_trichotomy s s' with hlt | rfl | hgt
  · exact absurd heq (hpw _ _ hl hl' hlt)
  · rfl
  · exact absurd heq.symm (hpw _ _ hl' hl hgt)

/-! ## The receivers -/

theorem c0_of_tlab {r i : ℕ} (hr : r < 876) {γ : FLab} (h : tlab r i = some γ)
    (hl : isLaunch γ = false) :
    c0 r i = enc0 γ + 1 ∧ enc0 γ < 876 := by
  rcases c0_cases r i hr with ⟨h0, -⟩ | ⟨x, hx, -, hc, hlt⟩ | ⟨p, k, hx, -⟩
  · rw [h] at h0
    cases h0
  · rw [h] at hx
    cases hx
    exact ⟨hc, hlt⟩
  · rw [h] at hx
    cases hx
    cases hl

/-- A blank face has no receivers. -/
theorem recvG_blank {r i : ℕ} (hr : r < 876) (h : tlab r i = none) : recvG r i = [] := by
  unfold recvG
  rw [codeG_base r i hr, if_pos]
  unfold c0
  rw [h]
  rfl

/-- **The receivers of a producing face of a pass-`0` row are exactly the next template row.** -/
theorem recvG_step {r r' : ℕ} (hr : r < 876) (hr' : r' < 876) {d : Direction 3} {γ : FLab}
    (ha : tlab r (idx d) = some γ) (hl : isLaunch γ = false) (hdir : dirFL γ = d.opposite)
    (hb : tlab r' (idx d.opposite) = some γ) : recvG r (idx d) = [r'] := by
  obtain ⟨hc, hlt⟩ := c0_of_tlab hr ha hl
  obtain ⟨hc', -⟩ := c0_of_tlab hr' hb hl
  unfold recvG
  rw [codeG_base r _ hr, hc, if_neg (by omega), oppI_idx]
  apply eq_of_mem_iff (bucketG_sorted _ _) (List.pairwise_singleton _ _)
  intro s
  rw [mem_bucketG, List.mem_singleton]
  constructor
  · rintro ⟨hs, hcs⟩
    by_cases hfan : 7884 ≤ s
    · have hk : s - 7884 < 2 := by omega
      have h := codeG_fan (s - 7884) (idx d.opposite) hk
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · rcases codeG_decomp s (idx d.opposite) (by omega) with ⟨-, h⟩ | ⟨h0, -, h⟩ | ⟨-, -, h, -⟩
      · omega
      · have hs876 : s < 876 := by
          by_contra hge
          have : 1 ≤ s / 876 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
          omega
        have hmod : s % 876 = s := Nat.mod_eq_of_lt hs876
        have hdiv : s / 876 = 0 := Nat.div_eq_of_lt hs876
        rw [hmod, hdiv] at h
        have hc0 : c0 s (idx d.opposite) = enc0 γ + 1 := by omega
        rcases c0_cases s (idx d.opposite) hs876 with ⟨-, h'⟩ | ⟨x, hx, hxl, h', -⟩ | ⟨p, k, -, h'⟩
        · omega
        · have hxe : enc0 x = enc0 γ := by omega
          have hγ := (enc0_spec γ (tlab_occ r _ hr γ ha) hl).2
          have hxx := (enc0_spec x (tlab_occ s _ hs876 x hx) hxl).2
          have hxγ : x = γ := by rw [← hxx, hxe, hγ]
          subst hxγ
          exact row_of_input hs876 hr' hx hb hdir
        · have := enc0_lu_lt p.flip
          omega
      · omega
  · intro hs
    rw [hs]
    exact ⟨by omega, by rw [codeG_base r' _ hr', hc']⟩

end Tile.Construction.Passes.Fup.StepG
