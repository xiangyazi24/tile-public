/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.NewRegistration
import Tile.Construction.Passes.Delay.AdjacentConsistent
import Tile.Construction.Passes.Delay.FieldSeparation
import Tile.Construction.Passes.Delay.SpellFaithful2
import Tile.Construction.Passes.Tdm.DelaySeparation
import Tile.Construction.Passes.Delay.DepositTdmBoundary
import Tile.Construction.Family.ProbeTailOwnForeign
import Tile.Construction.Passes.Delay.StemClash

/-! Retained original DELAY tail registration. The source-field lemmas
below distinguish actual keyed generators symbolically; they do not scan
stock rows or identify a full receiver from its orientation alone. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.TailRegistration
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
noncomputable section
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

private abbrev NoHash (s : String) : Prop := '#' ∉ s.toList
private theorem noHash_append {s t : String} (hs : NoHash s) (ht : NoHash t) : NoHash (s++t) := by
  simpa only [NoHash,String.toList_append,List.mem_append,not_or] using And.intro hs ht
private theorem noHash_digits (n : Nat) : '#' ∉ Nat.toDigits 10 n := by
  intro h
  have hd:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n '#' h
  contradiction
private theorem noHash_nat (n : Nat) : NoHash (toString n) := by
  simpa [NoHash] using noHash_digits n

/-- Both real port-prefix grammars contain only original literal chunks,
parity/first flags and decimal indices, never the key delimiter. -/
private theorem noHash_parity (p : Parity) :
    NoHash (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) := by cases p <;> decide

private theorem noHash_route (p : Parity) (port : RoutePort) :
    NoHash (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) := by
  have hp:=noHash_parity p
  cases port with
  | tailEdge n | headEdge n | excursionEdge n =>
    have hn:=noHash_nat n
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | tailFork | upperStart =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | lowerStart first =>
    have hf : NoHash (if first then "first" else "middle") := by cases first <;> decide
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | lowerEdge first n =>
    have hn:=noHash_nat n
    have hf : NoHash (if first then "first" else "middle") := by cases first <;> decide
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide

private theorem noHash_west (p : Parity) (port : Tile.Construction.Passes.Delay.West.WestPort) :
    NoHash (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port) := by
  have hp:=noHash_parity p
  cases port with
  | entrance | arrive =>
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | edge n =>
    have hn:=noHash_nat n.val
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide

/-- Split at the first actual key delimiter. Arbitrary suffixes include
both mode and physical-frame encodings, without affecting the first key character. -/
private theorem dly_key_ne_tdm (a b : String) (ha : NoHash a) (hb : NoHash b)
    (key : DKey) (u v : String) :
    a++"#"++Tile.Construction.Passes.Delay.WestSpelling.keySpell key++u ≠ b++"#T"++v := by
  intro h
  obtain ⟨tail,ht⟩:=Tile.Construction.Passes.Delay.FieldGrammar.key_head key
  rw [ht] at h
  have hh:=congrArg String.toList h
  simp only [String.toList_append,String.toList_singleton,List.append_assoc,
    List.singleton_append] at hh
  change a.toList ++ '#' :: 'D' :: (tail.toList ++ u.toList) =
    b.toList ++ '#' :: 'T' :: v.toList at hh
  have split:= (Tile.Construction.Passes.Delay.SpellFaithful2.split_avoid (fun c : Char=>c='#')
    (x:=a.toList) (y:=b.toList)
    (fun c hc he=>ha (he ▸ hc)) (fun c hc he=>hb (he ▸ hc)) rfl rfl).mp hh
  have hd:=congrArg List.head? split.2.2
  exact (by decide : ('D' : Char) ≠ 'T') (by simpa only [List.head?_cons,Option.some.injEq] using
                                              hd)

/-- Only actual route/west semantic labels are queried here. -/
private def RouteQuery : Label → Prop
  | .route .. | .west _ => True
  | _ => False

private theorem query_parts (g : Label) (hg : RouteQuery g) :
    ∃ a k tail, NoHash a ∧ Tile.Construction.Passes.Delay.Spelling.spell g=
      a++"#"++Tile.Construction.Passes.Delay.WestSpelling.keySpell k++tail := by
  cases g with
  | route mu p k port =>
    exact ⟨_,k,"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu,noHash_route p port,by
      simp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.Spelling.routeSpell,String.append_assoc]⟩
  | west w =>
    exact ⟨_,w.key,"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell w.mode,
        noHash_west w.parity w.port,by
      simp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,String.append_assoc]⟩
  | _ => cases hg

private theorem query_frame (g : Label) (hg : RouteQuery g) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j=
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.Spelling.spell g)
          j := by
  cases g with
  | route mu p key port =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | west w =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | _ => cases hg

/-- Exact source-label separation after independently chosen physical frames. -/
private def Apart (s : String) : Prop :=
  ∀ (g : Label), RouteQuery g → ∀ j k : Fin 4,
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
        Tile.Construction.Labels.SourceSpell.frame s k

private theorem keyed_tdm_apart (base : String) (hbase : NoHash base)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Tile.Construction.Passes.Tdm.Core.Mode) :
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.keyed j mu base) := by
  intro g hg r k eq
  obtain ⟨a,key,tail,ha,hgspell⟩:=query_parts g hg
  rw [query_frame g hg,Tile.Construction.Labels.SourceSpell.frame,
      Tile.Construction.Labels.SourceSpell.suffix,hgspell] at eq
  have he : a++"#"++Tile.Construction.Passes.Delay.WestSpelling.keySpell key++
      (tail++(if r.val=0 then "" else "@F"++toString r.val)) =
      base++"#T"++("DM"++toString (j.val+1)++(if mu then "~T" else "~D")++
        (if k.val=0 then "" else "@F"++toString k.val)) := by
    simp only [show "#T" = "#"++"T" from rfl, show "TDM" = "T"++"DM" from rfl]
    simpa only [Tile.Construction.Passes.Tdm.RouteFamily.keyed,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
      Tile.Construction.Passes.Tdm.Core.modeSpell,show "TDM" = "T"++"DM" from rfl,
          Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix,
          String.append_assoc]
      using eq
  exact dly_key_ne_tdm a base ha hbase key _ _ he

private theorem noHash_intercalate (xs : List String) (hx : ∀ s ∈ xs, NoHash s) :
    NoHash (String.intercalate "," xs) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases xs with
    | nil => simpa using hx a (by simp)
    | cons b xs =>
      rw [String.intercalate_cons_cons]
      exact noHash_append (noHash_append (hx a (by simp)) (by decide))
        (ih (fun s hs=>hx s (List.mem_cons_of_mem _ hs)))

private theorem routeLabel_apart (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode)
    (family : String) (fields : List String) (hf : NoHash family)
    (hfields : ∀ s ∈ fields, NoHash s) :
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j mu family fields) := by
  apply keyed_tdm_apart
  exact noHash_append (noHash_append (noHash_append
    (noHash_append (by decide) hf) (by decide))
    (noHash_intercalate fields hfields)) (by decide)

private theorem tdm_parity_noHash (p : Tile.Construction.Passes.Tdm.Core.Parity) :
    NoHash (Tile.Construction.Passes.Tdm.Core.parityName p) := by cases p <;> decide

/-- All actual private TDM route labels carry their own TDM key. The
source prefixes are proved delimiter-free here, not assumed for arbitrary bases. -/
theorem tdm_private_route_labels (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) :
    (∀ n, Apart (Tile.Construction.Passes.Tdm.RouteFamily.tailEdge j mu p n)) ∧
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.tailFork j mu p) ∧
    (∀ first, Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mu p first)) ∧
    (∀ first n, Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge j mu p first n)) ∧
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.westIn j mu p) ∧
    (∀ n, Apart (Tile.Construction.Passes.Tdm.RouteFamily.westEdge j mu p n)) ∧
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.westArrive j mu p) ∧
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.upperStart j mu p) ∧
    (∀ n, Apart (Tile.Construction.Passes.Tdm.RouteFamily.headEdge j mu p n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros
  all_goals apply routeLabel_apart
  all_goals first | decide | skip
  all_goals
    have hn : ∀ n : Nat, '#' ∉ (toString n).toList := noHash_nat
    have hp : '#' ∉ (Tile.Construction.Passes.Tdm.Core.parityName p).toList := tdm_parity_noHash p
    simp [NoHash,hp,noHash_digits]
    all_goals split_ifs <;> simp [NoHash,noHash_digits]


/-- A literal source prefix fixes a character before any dynamic payload. -/
private def AvoidAt (s : String) (n : Nat) (c : Char) : Prop :=
  ∃ d, d ≠ c ∧ s.toList[n]? = some d
private theorem avoid_append {s : String} (t : String) {n : Nat} {c : Char}
    (h : AvoidAt s n c) : AvoidAt (s++t) n c := by
  obtain ⟨d,hd,he⟩:=h
  exact ⟨d,hd,Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append s t n d he⟩

private theorem query_avoid (g : Label) (hg : RouteQuery g) (n : Nat) (c : Char)
    (hr : ∀ p port, AvoidAt (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) n c)
    (hw : ∀ p port, AvoidAt (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port) n c) :
    AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) n c := by
  cases g with
  | route mu p key port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell]
    repeat apply avoid_append
    exact hr p port
  | west w =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell]
    repeat apply avoid_append
    exact hw w.parity w.port
  | _ => cases hg

private theorem query_avoid7 (g : Label) (hg : RouteQuery g) (c : Char)
    (hc : c='n' ∨ c='s') : AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) 7 c := by
  apply query_avoid g hg
  · intro p port
    rcases hc with rfl | rfl
    all_goals cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip
  · intro p port
    rcases hc with rfl | rfl
    all_goals cases port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip

private theorem query_avoid13 (g : Label) (hg : RouteQuery g) :
    AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) 13 's' := by
  apply query_avoid g hg
  · intro p port
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip
  · intro p port
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip

private theorem apart_of_char (s : String) (n : Nat) (c : Char)
    (hquery : ∀ g, RouteQuery g → AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) n c)
    (hs : s.toList[n]?=some c) : Apart s := by
  intro g hg j k he
  obtain ⟨d,hd,hgchar⟩:=hquery g hg
  have h1:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j n d hgchar
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ k n c hs
  rw [query_frame g hg] at he
  rw [he,h2] at h1
  exact hd (Option.some.inj h1.symm)

private theorem resetStart_apart (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p : Bool) : Apart (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j mu p) := by
  apply apart_of_char _ 13 's' query_avoid13
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
      Tile.Construction.Passes.Tdm.Core.modeSpell]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

private theorem shear_apart (crossed : String) (k : Nat) :
    Apart (Tile.Construction.Family.F0Tdm.shearSpelling crossed k) := by
  apply apart_of_char _ 7 's' (fun g hg=>query_avoid7 g hg _ (Or.inr rfl))
  dsimp only [Tile.Construction.Family.F0Tdm.shearSpelling]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

private theorem nextLaunch_apart (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p : Bool) : Apart (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p) := by
  apply apart_of_char _ 7 'n' (fun g hg=>query_avoid7 g hg _ (Or.inl rfl))
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Tdm.North.lo,Tile.Construction.Passes.Tdm.North.localLab,
      Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
          Tile.Construction.Passes.Tdm.Core.modeSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  · dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide

/-- Every nonblank face of an original physical source tile is separated. -/
private def TileApart (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e=some l → Apart l

private theorem serialTile_apart (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String) (edge : Nat→String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Apart incoming) (hedge : ∀ n, Apart (edge n)) (hg : Apart g) :
    TileApart (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
        (some (d,g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first | (subst h; exact hedge _) | (obtain ⟨-,rfl⟩:=h; exact hedge _)

private theorem role_apart (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileApart (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j mu p r) := by
  obtain ⟨hTE,hTF,hLS,hLE,hWI,hWE,hWA,hUS,hHE⟩:=tdm_private_route_labels j mu p
  have hR:=resetStart_apart j mu p
  have hN:=nextLaunch_apart j mu p
  cases r with
  | tail i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
    apply serialTile_apart <;> assumption
  | tailFork =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hLS true
  | lowerFirst i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
    apply serialTile_apart
    · exact hLS true
    · exact hLE true
    · exact hWI
  | lowerMiddle i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
    apply serialTile_apart
    · exact hLS false
    · exact hLE false
    · exact hWI
  | west i =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
    split_ifs at h <;> cases h <;>
      first | assumption | exact hWE _
  | middleFork =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hLS false
  | head i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.headTile]
    apply serialTile_apart <;> assumption

private theorem withFace_some_apart {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileApart t) (hg : Apart g) : TileApart (Tile.Construction.Family.F0Tdm.withFace t f
        (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h
private theorem withFace_none_apart {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileApart t) : TileApart (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h
private theorem ite_apart {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileApart a) (hb : TileApart b) : TileApart (if c then a else b) := by
  split <;> assumption
private theorem shearBridgeTile_apart (crossed : String) (k : Nat) (i o : Direction 3) :
    TileApart (Tile.Construction.Family.F0Tdm.shearBridgeTile crossed k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shear_apart _ _

private theorem routeBase_apart (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
        TileApart (Tile.Construction.Passes.Tdm.RouteShear.baseTile j mu p r) := by
  have hr:=role_apart j mu p
  have hLF : ∀ i, TileApart (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j mu p true i) :=
    fun i=>hr (.lowerFirst i)
  have hLM : ∀ i, TileApart (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j mu p false i) :=
    fun i=>hr (.lowerMiddle i)
  have hH : ∀ i, TileApart (Tile.Construction.Passes.Tdm.RouteFamily.headTile j mu p i) :=
      fun i=>hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
      Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
    Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _ | exact hLM _ | exact hH _ | exact hr _ | exact shear_apart _ _
      | apply ite_apart | apply withFace_none_apart | apply withFace_some_apart)

/-- The actual sheared TDM route generator has no retained DELAY route or
west label on any face, after independent physical rotations. This covers
its real reset and final launch overrides as well as every private shear. -/
theorem tdm_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) :
    ∀ e l, t e=some l → ∀ g, RouteQuery g → ∀ j k : Fin 4,
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
          Tile.Construction.Labels.SourceSpell.frame l k := by
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp ht
  change TileApart (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_apart _ _ _ r
  | bridge c k =>
    simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
    unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
    split <;> exact ite_apart (shearBridgeTile_apart _ _ _ _) (shearBridgeTile_apart _ _ _ _)


/-- The same first-delimiter argument applies to any actual foreign key
whose leading character differs from the DELAY key's `D`. -/
private theorem other_key_apart (base : String) (hb : NoHash base)
    (c : Char) (hc : c ≠ 'D') (suffix : String) :
    Apart (base++"#"++String.singleton c++suffix) := by
  intro g hg j k he
  obtain ⟨a,key,tail,ha,hgspell⟩:=query_parts g hg
  obtain ⟨rest,hkey⟩:=Tile.Construction.Passes.Delay.FieldGrammar.key_head key
  rw [query_frame g hg,Tile.Construction.Labels.SourceSpell.frame,
      Tile.Construction.Labels.SourceSpell.suffix,hgspell,hkey] at he
  have hh:=congrArg String.toList he
  simp only [Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix,
      String.toList_append,
    String.toList_singleton,List.append_assoc,List.singleton_append] at hh
  change a.toList ++ '#' :: 'D' :: (rest.toList ++ (tail.toList ++ _)) =
    base.toList ++ '#' :: c :: (suffix.toList ++ _) at hh
  have hsplit:=(Tile.Construction.Passes.Delay.SpellFaithful2.split_avoid (fun x : Char=>x='#')
    (x:=a.toList) (y:=base.toList)
    (fun x hx he=>ha (he ▸ hx)) (fun x hx he=>hb (he ▸ hx)) rfl rfl).mp hh
  have hd:=congrArg List.head? hsplit.2.2
  exact hc (by simpa only [List.head?_cons,Option.some.injEq] using hd.symm)

private theorem tdn_keyed_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (base : String)
    (hb : NoHash base) : Apart (Tile.Construction.Passes.Tdn.Route.keyed j base) := by
  unfold Tile.Construction.Passes.Tdn.Route.keyed Tile.Construction.Passes.Tdn.Core.keyName
  split
  · simpa only [show "TDN"="T"++"DN" from rfl,
      show String.singleton 'T'="T" from by decide,String.append_assoc] using
      other_key_apart base hb 'T' (by decide) ("DN"++toString (j.val+1))
  · simpa only [show "Q6SER-land"="Q"++"6SER-land" from rfl,
      show String.singleton 'Q'="Q" from by decide,String.append_assoc] using
      other_key_apart base hb 'Q' (by decide) "6SER-land"

private theorem tdn_routeLabel_apart (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (family : String) (fields : List String) (hf : NoHash family)
    (hfields : ∀ s ∈ fields, NoHash s) :
    Apart (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  apply tdn_keyed_apart
  exact noHash_append (noHash_append (noHash_append
    (noHash_append (by decide) hf) (by decide))
    (noHash_intercalate fields hfields)) (by decide)

private theorem tdn_private_labels (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    (∀ n, Apart (Tile.Construction.Passes.Tdn.Route.tailEdge j p n)) ∧
    Apart (Tile.Construction.Passes.Tdn.Route.tailFork j p) ∧
    (∀ first, Apart (Tile.Construction.Passes.Tdn.Route.lowerStart j p first)) ∧
    (∀ first n, Apart (Tile.Construction.Passes.Tdn.Route.lowerEdge j p first n)) ∧
    Apart (Tile.Construction.Passes.Tdn.Route.westIn j p) ∧
    (∀ n, Apart (Tile.Construction.Passes.Tdn.Route.westEdge j p n)) ∧
    Apart (Tile.Construction.Passes.Tdn.Route.westArrive j p) ∧
    Apart (Tile.Construction.Passes.Tdn.Route.upperStart j p) ∧
    (∀ n, Apart (Tile.Construction.Passes.Tdn.Route.headEdge j p n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros
  all_goals apply tdn_routeLabel_apart
  all_goals first | decide | skip
  all_goals
    have hp : '#' ∉ (Tile.Construction.Passes.Tdn.Core.parityName p).toList := by cases p <;> decide
    simp [NoHash,hp,noHash_digits]
    all_goals split_ifs <;> simp [NoHash,noHash_digits]

private theorem tdn_reset_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Apart (Tile.Construction.Passes.Tdn.Core.resetStart j p) := by
  apply apart_of_char _ 13 's' query_avoid13
  dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide
private theorem tdn_shear_apart (crossed : String) (k : Nat) :
    Apart (Tile.Construction.Passes.Tdn.Core.shearSpelling crossed k) := by
  apply apart_of_char _ 7 's' (fun g hg=>query_avoid7 g hg _ (Or.inr rfl))
  dsimp only [Tile.Construction.Passes.Tdn.Core.shearSpelling]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide
private theorem tdn_launch_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Apart (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  apply apart_of_char _ 7 'n' (fun g hg=>query_avoid7 g hg _ (Or.inl rfl))
  unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
  split <;> dsimp only [Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.q6serLaunch,
    Tile.Construction.Passes.Tdn.Core.northBase]
  all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  all_goals decide

private theorem tdn_role_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (r : Tile.Construction.Passes.Tdn.Route.Role) :
    TileApart (Tile.Construction.Passes.Tdn.Route.roleTile j p r) := by
  obtain ⟨hTE,hTF,hLS,hLE,hWI,hWE,hWA,hUS,hHE⟩:=tdn_private_labels j p
  have hR:=tdn_reset_apart j p
  have hN:=tdn_launch_apart j p
  cases r with
  | tail i =>
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.tailTile]
    apply serialTile_apart <;> assumption
  | tailFork =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.tailForkTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hLS true
  | lowerFirst i =>
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.lowerTile]
    apply serialTile_apart
    · exact hLS true
    · exact hLE true
    · exact hWI
  | lowerMiddle i =>
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.lowerTile]
    apply serialTile_apart
    · exact hLS false
    · exact hLE false
    · exact hWI
  | west i =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.westTile] at h
    split_ifs at h <;> cases h <;>
      first | assumption | exact hWE _
  | middleFork =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.middleForkTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hLS false
  | head i =>
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.headTile]
    apply serialTile_apart <;> assumption

private theorem tdn_shearBridge_apart (crossed : String) (k : Nat) (i o : Direction 3) :
    TileApart (Tile.Construction.Passes.Tdn.Station.shearBridgeTile crossed k i o) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
      Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> exact tdn_shear_apart _ _

private theorem tdn_routeBase_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (r : Tile.Construction.Passes.Tdn.Route.Role) : TileApart
        (Tile.Construction.Passes.Tdn.Route.baseTile j p r) := by
  have hr:=tdn_role_apart j p
  have hLF : ∀ i, TileApart (Tile.Construction.Passes.Tdn.Route.lowerTile j p true i) :=
    fun i=>hr (.lowerFirst i)
  have hLM : ∀ i, TileApart (Tile.Construction.Passes.Tdn.Route.lowerTile j p false i) :=
    fun i=>hr (.lowerMiddle i)
  have hH : ∀ i, TileApart (Tile.Construction.Passes.Tdn.Route.headTile j p i) :=
      fun i=>hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdn.Route.baseTile,
      Tile.Construction.Passes.Tdn.Route.clearAndSet,
    Tile.Construction.Passes.Tdn.Route.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _ | exact hLM _ | exact hH _ | exact hr _ | exact tdn_shear_apart _ _
      | apply ite_apart | apply withFace_none_apart | apply withFace_some_apart)

/-- TDN uses `TDN...` keys and its actual final `Q6SER-land` key; both
are separated without treating the last pass as a TDN-spelled key. -/
theorem tdn_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.Route.shearedRouteFamily.stock) :
    ∀ e l, t e=some l → ∀ g, RouteQuery g → ∀ j k : Fin 4,
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
          Tile.Construction.Labels.SourceSpell.frame l k := by
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp ht
  change TileApart (Tile.Construction.Passes.Tdn.Route.shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact tdn_routeBase_apart _ _ r
  | bridge c k =>
    simp only [Tile.Construction.Passes.Tdn.Route.shearedRoleTile]
    unfold Tile.Construction.Passes.Tdn.Route.bridgeTile
    split <;> exact ite_apart (tdn_shearBridge_apart _ _ _ _) (tdn_shearBridge_apart _ _ _ _)


private theorem query_tagged (g : Label) (hg : RouteQuery g) :
    Tile.Construction.Family.F0DelayTagged.taggedSpell
        g=(Tile.Construction.Passes.Delay.Spelling.spell g,0) := by
  cases g <;> try cases hg
  all_goals rfl

private theorem typed_query_preimage (a g : Label) (hg : RouteQuery g)
    (h : Tile.Construction.Passes.Delay.Spelling.spell
        a=Tile.Construction.Passes.Delay.Spelling.spell g) : a=g := by
  cases g with
  | route mu p key port => exact Tile.Construction.Passes.Delay.RouteSpelling.route_preimage a mu p
                              key port h
  | west w => exact Tile.Construction.Passes.Delay.WestSpelling.west_preimage a w h
  | _ => cases hg

/-- The original keyed route/west spelling determines its complete typed
label and physical frame. The gate's intrinsic frame is retained in the
comparison and excluded by its actual north namespace. -/
theorem dly_route_preimage (a g : Label) (hg : RouteQuery g) (j r : Fin 4)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j =
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) : a=g ∧ j=r := by
  have hr : Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell a).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell a).2+j) =
      Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+r) := by
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel] at h
    change Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell a).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell a).2+j) =
      Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+r) at h
    exact h
  obtain ⟨hb,hframe⟩:=Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _
      _ _
    (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell a)
        (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell g) hr
  have hq:=query_tagged g hg
  rw [hq] at hb hframe
  have ha : a=g := by
    cases a with
    | gate mu p =>
      have hc:=query_avoid7 g hg 'n' (Or.inl rfl)
      obtain ⟨c,hc,hpos⟩:=hc
      change Tile.Construction.Family.F0DelayTagged.gateBase mu
          p=Tile.Construction.Passes.Delay.Spelling.spell g at hb
      rw [← hb,Tile.Construction.Passes.Delay.DepositCatalogForeign.gate_namespace] at hpos
      exact False.elim (hc (Option.some.inj hpos.symm))
    | north mu port => exact typed_query_preimage _ g hg hb
    | guide mu p next port => exact typed_query_preimage _ g hg hb
    | excursion mu p key port => exact typed_query_preimage _ g hg hb
    | resetStart mu p token => exact typed_query_preimage _ g hg hb
    | west w => exact typed_query_preimage _ g hg hb
    | route mu p key port => exact typed_query_preimage _ g hg hb
  subst a
  rw [hq] at hframe
  exact ⟨rfl,by simpa only [Prod.snd,zero_add] using hframe⟩

/-- Full physical DELAY receiver projection for the original retained
route/west ports, with the component frame recovered from the actual glue. -/
theorem dly_route_fibre (g : Label) (hg : RouteQuery g)
    (j r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre
      ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ↔
    j=r ∧ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j u=t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨u,hu,rfl⟩:=(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp hs
    rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at hf
    obtain ⟨a,ha,hspell⟩:=Option.map_eq_some_iff.mp hf
    obtain ⟨rfl,rfl⟩:=dly_route_preimage a g hg j r hspell
    refine ⟨rfl,u,Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu,?_⟩,rfl⟩
    simpa only [Equiv.symm_apply_apply] using ha
  · rintro ⟨rfl,u,hu,rfl⟩
    obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp hu
    apply Tile.Construction.Family.Family.mem_fibre.mpr
    refine ⟨(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j _).mpr ⟨u,hs,rfl⟩,
        ?_⟩
    simp only [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply,hf,Option.map_some]


/-- Exactly the retained tail output alphabet, excluding its assigned
input tailFork and the excised prefix edges. -/
private def RetainedQuery : Label → Prop
  | .west _ => True
  | .route _ _ _ (.lowerStart _) | .route _ _ _ .upperStart
  | .route _ _ _ (.lowerEdge _ _) | .route _ _ _ (.headEdge _) => True
  | _ => False
private theorem retained_route (g : Label) (hg : RetainedQuery g) : RouteQuery g := by
  cases g <;> try cases hg
  all_goals trivial

private theorem query_avoid0 (g : Label) (hg : RouteQuery g) :
    AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) 0 '!' := by
  apply query_avoid g hg
  · intro p port
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
  · intro p port
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]

/-- First-character separation leaves the old-stock bound opaque and
requires no bound at all on the actual route ordinal. -/
theorem fresh_ne_route (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) (j r : Fin 4)
    (g : Label) (hg : RouteQuery g) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f j ≠
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r := by
  have hb : (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase f).toList[0]?=some
      '!' := by
    have hbang : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]?=some '!' := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
          List.replicate_succ]
      rfl
    exact Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append _ _ 0 '!'
      (Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append _ _ 0 '!' hbang)
  have ha:=apart_of_char (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase f) 0 '!'
      query_avoid0 hb
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
  exact (ha g hg r j).symm

/-- New repaired-prefix tiles receive none of the actual retained route
outputs, on any physical face or frame. -/
theorem new_retained_fibre_empty (g : Label) (hg : RetainedQuery g)
    (r : Fin 4) (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairInternal.newFibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩:=(Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp hs
  have hq:=retained_route g hg
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hfinal,_,hspell⟩
  · have he:=(dly_route_preimage _ g hq j r hspell.symm).1
    have hg': RetainedQuery (.resetStart a.1 a.2.1 (.live
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a))) :=
      he.symm ▸ hg
    exact hg'
  · exact fresh_ne_route _ j r g hq hfresh.symm
  · have he:=(dly_route_preimage l g hq j r hspell.symm).1
    have hl : ¬ RetainedQuery l := by
      obtain
          ⟨ph,bit,first,final,hkey⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
      rw [hkey] at hfinal
      cases final <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,
          Option.some.injEq,
        Prod.mk.injEq] at hfinal
      all_goals obtain ⟨_,rfl⟩:=hfinal
      all_goals exact fun h=>h
    exact hl (he.symm ▸ hg)


private theorem route_namespace (p : Parity) (port : RoutePort) :
    (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port).toList[7]?=some 'r' ∨
    (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port).toList[7]?=some 'e' := by
  cases port with
  | tailEdge n | lowerEdge first n | headEdge n | excursionEdge n =>
    right
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  | tailFork | lowerStart first | upperStart =>
    left
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
private theorem west_namespace (p : Parity) (port : Tile.Construction.Passes.Delay.West.WestPort) :
    (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port).toList[7]?=some 'r' ∨
    (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port).toList[7]?=some 'e' := by
  cases port with
  | edge n =>
    right
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  | entrance | arrive =>
    left
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide

private theorem namespace_append (s t : String)
    (hs : s.toList[7]?=some 'r' ∨ s.toList[7]?=some 'e') :
    (s++t).toList[7]?=some 'r' ∨ (s++t).toList[7]?=some 'e' := by
  rcases hs with hr | he
  · exact Or.inl (Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append _ _ _ _ hr)
  · exact Or.inr (Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append _ _ _ _ he)
private theorem query_namespace (g : Label) (hg : RouteQuery g) :
    (Tile.Construction.Passes.Delay.Spelling.spell g).toList[7]?=some 'r' ∨
    (Tile.Construction.Passes.Delay.Spelling.spell g).toList[7]?=some 'e' := by
  cases g with
  | route mu p key port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell]
    repeat apply namespace_append
    exact route_namespace p port
  | west w =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell]
    repeat apply namespace_append
    exact west_namespace w.parity w.port
  | _ => cases hg
private theorem apart_namespace (s : String) (c : Char) (hc : c ≠ 'r') (he : c ≠ 'e')
    (hs : s.toList[7]?=some c) : Apart s := by
  apply apart_of_char s 7 c _ hs
  intro g hg
  rcases query_namespace g hg with hr | he'
  · exact ⟨'r',Ne.symm hc,hr⟩
  · exact ⟨'e',Ne.symm he,he'⟩

private theorem route_mode (g : Label) (hg : RouteQuery g) :
    ∃ stem mu, Tile.Construction.Passes.Delay.Spelling.spell g=
      stem++"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu := by
  cases g with
  | route mu p key port => exact ⟨_,mu,rfl⟩
  | west w => exact ⟨_,w.mode,rfl⟩
  | _ => cases hg
private theorem closed_apart (s : String) (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed
    s) : Apart s := by
  intro g hg j k he
  obtain ⟨stem,mu,hmode⟩:=route_mode g hg
  rw [query_frame g hg,
      hmode,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at he
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed stem mu s hs j k he

private theorem trv_keyed_apart (key : Tile.Construction.Travel.TrvKey.Key) (base : String)
    (hb : NoHash base) : Apart (Tile.Construction.Travel.TrvRoute.keyed key base) := by
  obtain ⟨tail,hkey⟩:=Tile.Construction.Passes.Delay.DepositTravelQueries.key_prefix key
  unfold Tile.Construction.Travel.TrvRoute.keyed
  rw [hkey]
  simpa only [show "TRV"="T"++"RV" from rfl,
    show String.singleton 'T'="T" from by decide,String.append_assoc] using
    other_key_apart base hb 'T' (by decide) ("RV"++tail)
private theorem trv_routeLabel_apart (key : Tile.Construction.Travel.TrvKey.Key)
    (family : String) (fields : List String) (hf : NoHash family)
    (hfields : ∀ s ∈ fields, NoHash s) :
    Apart (Tile.Construction.Travel.TrvRoute.routeLabel key family fields) := by
  apply trv_keyed_apart
  exact noHash_append (noHash_append (noHash_append
    (noHash_append (by decide) hf) (by decide))
    (noHash_intercalate fields hfields)) (by decide)
private theorem trv_private_labels (p : Parity) (key : Tile.Construction.Travel.TrvKey.Key) :
    (∀ n, Apart (Tile.Construction.Travel.TrvRoute.tailEdge p key n)) ∧
    Apart (Tile.Construction.Travel.TrvRoute.tailFork p key) ∧
    (∀ first, Apart (Tile.Construction.Travel.TrvRoute.lowerStart p key first)) ∧
    (∀ first n, Apart (Tile.Construction.Travel.TrvRoute.lowerEdge p key first n)) ∧
    Apart (Tile.Construction.Travel.TrvRoute.westIn p key) ∧
    (∀ n, Apart (Tile.Construction.Travel.TrvRoute.westEdge p key n)) ∧
    Apart (Tile.Construction.Travel.TrvRoute.westArrive p key) ∧
    Apart (Tile.Construction.Travel.TrvRoute.upperStart p key) ∧
    (∀ n, Apart (Tile.Construction.Travel.TrvRoute.headEdge p key n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros
  all_goals apply trv_routeLabel_apart
  all_goals first | decide | skip
  all_goals
    have hp : '#' ∉ (Tile.Construction.Travel.TrvSpelling.paritySpell p).toList := by
        cases p <;> decide
    simp [NoHash,hp,noHash_digits]
    all_goals split_ifs <;> simp [NoHash,noHash_digits]

private theorem trv_launch_apart (p : Parity) (key : Tile.Construction.Travel.TrvKey.Key) :
    Apart (Tile.Construction.Travel.TrvRoute.nextLaunch p key) := by
  apply apart_namespace _ 'n' (by decide) (by decide)
  cases key <;> dsimp only [Tile.Construction.Travel.TrvRoute.nextLaunch,
      Tile.Construction.Travel.TrvRoute.trvLaunch,
    Tile.Construction.Travel.TrvRoute.delayLaunch,Tile.Construction.Travel.TrvRoute.tdmLaunch,
        Tile.Construction.Travel.TrvRoute.tdnLaunch,
    Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase,
    Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase,Tile.Construction.Passes.Tdm.North.lo,
        Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.Core.modeSpell]
  all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  all_goals decide

private abbrev MovesApart (xs : List (Position 3 × PhysicalTile 3 String)) :=
  ∀ m ∈ xs, TileApart m.2
private theorem movesApart_append (xs ys : List (Position 3 × PhysicalTile 3 String)) :
    MovesApart (xs++ys) ↔ MovesApart xs ∧ MovesApart ys := by
  simp only [MovesApart,List.mem_append,or_imp,forall_and]
private theorem trv_serialPiece_apart (xs : List Tile.Construction.Travel.TrvRoute.Pt)
    (producer : Tile.Construction.Travel.TrvRoute.Pt) (incoming : String) (edge : Nat→String)
    (d : Direction 3) (g : String)
    (hin : Apart incoming) (hedge : ∀ n, Apart (edge n)) (hg : Apart g) :
    MovesApart (Tile.Construction.Travel.TrvRoute.serialPiece xs producer incoming edge
        (some (d,g))) := by
  intro m hm
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hm
  exact serialTile_apart xs producer incoming edge d g i hin hedge hg

private theorem trv_route_piece_apart (p : Parity) (key : Tile.Construction.Travel.TrvKey.Key)
    (n : Fin 5) :
    MovesApart (Tile.Construction.Travel.TrvRoute.routePiece p key n) := by
  obtain ⟨hTE,hTF,hLS,hLE,hWI,hWE,hWA,hUS,hHE⟩:=trv_private_labels p key
  have hTail (x : Int) : MovesApart (Tile.Construction.Travel.TrvRoute.tailPiece p key x) := by
    apply trv_serialPiece_apart
    · exact closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed _)
    · exact hTE
    · exact hTF
  have hLower (first : Bool) (x : Int) :
      MovesApart (Tile.Construction.Travel.TrvRoute.lowerPiece p key first x) :=
    trv_serialPiece_apart _ _ _ _ _ _ (hLS first) (hLE first) hWI
  have hHead : MovesApart (Tile.Construction.Travel.TrvRoute.headPiece p key) :=
    trv_serialPiece_apart _ _ _ _ _ _ hUS hHE (trv_launch_apart p key)
  have hForks : TileApart (Tile.Construction.Travel.TrvRoute.tailForkTile p key) ∧
      TileApart (Tile.Construction.Travel.TrvRoute.middleForkTile p key) := by
    constructor
    all_goals intro e l h
    · simp only [Tile.Construction.Travel.TrvRoute.tailForkTile] at h
      split_ifs at h <;> cases h <;> first | assumption | exact hLS true
    · simp only [Tile.Construction.Travel.TrvRoute.middleForkTile] at h
      split_ifs at h <;> cases h <;> first | assumption | exact hLS false
  have hWest (x : Int) : MovesApart (Tile.Construction.Travel.TrvRoute.westPiece p key x) := by
    intro m hm e l h
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hm
    dsimp only [Tile.Construction.Travel.TrvRoute.westTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hWE _
  unfold Tile.Construction.Travel.TrvRoute.routePiece
  simp only [movesApart_append]
  refine ⟨⟨⟨hTail _,?_⟩,?_⟩,hHead⟩
  · intro m hm
    obtain rfl:=List.mem_singleton.mp hm
    exact hForks.1
  · intro m hm
    obtain ⟨i,_,hm⟩:=List.mem_flatMap.mp hm
    have hs : MovesApart (Tile.Construction.Travel.TrvRoute.segmentPiece p key
        (decide (i+1=n.val+1)) (i+1)) := by
      unfold Tile.Construction.Travel.TrvRoute.segmentPiece
      simp only [movesApart_append]
      refine ⟨⟨hLower _ _,hWest _⟩,?_⟩
      intro m hm
      obtain rfl:=List.mem_singleton.mp hm
      exact hForks.2
    exact hs m hm

/-- Complete actual TRAVEL source, including closed station labels and
all original keyed route repetitions. -/
theorem trv_source_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) : TileApart t := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hs
  · obtain ⟨p,s,b,q,hm⟩:=(Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp hs
    intro e l hf
    obtain ⟨a,rfl⟩:=Tile.Construction.Passes.Delay.TrvStationExclusion.station_face_closed p s b q t
        hm e l hf
    exact closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed _)
  · obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp hs
    exact trv_route_piece_apart i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt)

theorem trv_retained_empty (j r : Fin 4) (g : Label) (hg : RetainedQuery g) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at hs
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hs
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hf
  obtain ⟨a,ha,he⟩:=Option.map_eq_some_iff.mp hf
  apply trv_source_apart u hu _ a ha g (retained_route g hg) r j
  simpa only [Tile.Construction.Frames.Frozen.label,Tile.Construction.Frames.Frozen.suffix,
      Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix]
    using he.symm


private theorem prefix_no_retained (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length)
    (e : Direction 3) (g : Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e=some g) : ¬ RetainedQuery
          g := by
  have hIn : ¬ RetainedQuery (.resetStart a.1 a.2.1 (.live
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a))) :=
    fun h=>h
  have hEdge (n : Nat) : ¬ RetainedQuery
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) n) := by
    obtain ⟨ph,bit,first,final,hkey⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit
        a
    rw [hkey,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
    exact fun h=>h
  have hFinal (d : Direction 3) (l : Label)
      (h : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a)=some (d,l)) : ¬ RetainedQuery
            l := by
    obtain ⟨ph,bit,first,final,hkey⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit
        a
    rw [hkey] at h
    cases final <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,
        Option.some.injEq,
      Prod.mk.injEq] at h
    all_goals obtain ⟨_,rfl⟩:=h
    all_goals exact fun h=>h
  obtain hi | ho | hfin:=Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
    (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
    i e g hf
  · obtain ⟨_,hg⟩:=hi
    split_ifs at hg
    · exact hg ▸ hIn
    · exact hg ▸ hEdge _
  · obtain ⟨_,_,hg⟩:=ho
    exact hg ▸ hEdge _
  · exact hFinal e g hfin.2

/-- No removed old deposit-prefix type has an occupied retained-route
query face. This uses original serial source constructors, not a test of
all removed physical tiles. -/
theorem removed_no_retained (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.E) (g : Label)
        (hg : RetainedQuery g)
    (r : Fin 4) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) := by
  intro hf
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  change Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i) e =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) at hf
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at hf
  obtain ⟨l,hl,hspell⟩:=Option.map_eq_some_iff.mp hf
  obtain ⟨rfl,_⟩:=dly_route_preimage l g (retained_route g hg) j r hspell
  exact prefix_no_retained a i _ _ hl hg


/-- The actual TDM component is folded through the existing source entry
classification; orientation supplies a real spelling witness for every
nonblank station face, not merely a designated-input hypothesis. -/
theorem tdm_source_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) : TileApart t := by
  have hStation (hs : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock ∨
      t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileApart t := by
    obtain ⟨jm,mu,p,b,en,hen,rfl⟩:=Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t hs
    have ho:=Tile.Construction.Passes.Tdm.LabelDir.station_oriented jm mu p b en hen
    intro e l hf
    have hr : ∃ d, Tile.Construction.Passes.Tdm.LabelDir.RecvM l d := by
      by_cases he : e=en.ind
      · subst e; exact ⟨_,ho.1 l hf⟩
      · exact ⟨_,ho.2 e l hf he⟩
    obtain ⟨d,jm',mu',gamma,canonical,rfl,_⟩:=hr
    intro g hg r k
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne g jm' mu' gamma
          canonical r k
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · exact hStation (Or.inl hs)
  · exact hStation (Or.inr (Or.inl hg))
  · exact hStation (Or.inr (Or.inr hf))
  · exact tdm_route_apart t hr

theorem tdm_retained_empty (j r : Fin 4) (g : Label) (hg : RetainedQuery g) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  have hfaces : (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).FaceLabelsIn
      (fun _ s=>∃ a, Apart a ∧ Tile.Construction.Labels.SourceSpell.frame a j=s) := by
    intro i e s h
    change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
          (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i))) e=some s at h
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
        Tile.Construction.Frames.Frozen.tile_apply] at h
    obtain ⟨a,ha,he⟩:=Option.map_eq_some_iff.mp h
    have hn:=tdm_source_apart (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i)
      (Tile.Construction.Family.Family.gen_mem_stock
          Tile.Construction.Passes.Tdm.PassFamily.componentFamily i)
    refine ⟨a,hn _ a ha,?_⟩
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using he
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hfaces e _
  rintro ⟨a,ha,he⟩
  exact ha g (retained_route g hg) r j he.symm

/-- Every TDN station/bridge/guide/fork spelling is closed by the checked
source theorem; only the separately handled original route uses a key suffix. -/
theorem tdn_source_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) : TileApart t := by
  have hStation (hs : t ∈ Tile.Construction.Passes.Tdn.Station.shearedStationFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdn.GuideFork.guideFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdn.GuideFork.forkFamily.stock) : TileApart t := by
    obtain ⟨jn,p,b,en,hen,rfl⟩:=Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t hs
    have ho:=Tile.Construction.Passes.Tdn.StationOrient.station_oriented jn p b en hen
    intro e l hf
    have hr : ∃ d, Tile.Construction.Passes.Tdn.StationOrient.RecvN l d := by
      by_cases he : e=en.ind
      · subst e; exact ⟨_,ho.1 l hf⟩
      · exact ⟨_,ho.2 e l hf he⟩
    obtain ⟨d,gamma,canonical,rfl,_⟩:=hr
    exact closed_apart _ (Tile.Construction.Passes.Tdn.ComponentOrient.station_endsBr gamma
        canonical)
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · exact hStation (Or.inl hs)
  · exact hStation (Or.inr (Or.inl hg))
  · exact hStation (Or.inr (Or.inr hf))
  · exact tdn_route_apart t hr

theorem tdn_retained_empty (j r : Fin 4) (g : Label) (hg : RetainedQuery g) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Passes.Tdn.ComponentOrient.tdn_component_stock] at hs
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hs
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hf
  obtain ⟨a,ha,he⟩:=Option.map_eq_some_iff.mp hf
  apply tdn_source_apart u hu _ a ha g (retained_route g hg) r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using he.symm


/-! The seven original retained port heads are used only with the already
checked source stem grammars. Their arbitrary parity, index, key, mode and
physical-frame suffixes remain in the source label. -/
private def retainedHeads : List String :=
  ["c43-r1-reset-lower[", "c43-r1-reset-upper[",
   "c43-r1-edge[lower,", "c43-r1-edge[head,",
   "c43-r1-reset-west-in[", "c43-r1-edge[west,", "c43-r1-reset-arrive["]

private theorem head_append (h : String) (hh : h ∈ retainedHeads) (rest : String) :
    Tile.Construction.Family.OwnedCore.HeadIn retainedHeads (h++rest) :=
  ⟨h,hh,by rw [String.toList_append]; exact List.prefix_append _ _⟩

private theorem retained_head (g : Label) (hg : RetainedQuery g) (j : Fin 4) :
    Tile.Construction.Family.OwnedCore.HeadIn retainedHeads
        (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  rw [query_frame g (retained_route g hg) j]
  suffices h : Tile.Construction.Family.OwnedCore.HeadIn retainedHeads
      (Tile.Construction.Passes.Delay.Spelling.spell g) from
    h.append _
  have hmem (n : Fin 7) : retainedHeads[n.val] ∈ retainedHeads := List.getElem_mem n.isLt
  cases g with
  | route mu p k port =>
    cases port with
    | lowerStart first =>
      exact ((((((((head_append "c43-r1-reset-lower[" (hmem 0)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append ",").append
          (if first then "first" else "middle")).append "]").append "#").append
          (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | upperStart =>
      exact ((((((head_append "c43-r1-reset-upper[" (hmem 1)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append "]").append
          "#").append (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | lowerEdge first n =>
      exact ((((((((((head_append "c43-r1-edge[lower," (hmem 2)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append ",").append
          (if first then "first" else "middle")).append ",").append (toString n)).append "]").append
          "#").append (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | headEdge n =>
      exact ((((((((head_append "c43-r1-edge[head," (hmem 3)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append ",").append
          (toString n)).append "]").append "#").append
          (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | _ => cases hg
  | west w =>
    rcases w with ⟨mu,p,k,port⟩
    cases port with
    | entrance =>
      exact ((((((head_append "c43-r1-reset-west-in[" (hmem 4)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append "]").append
          "#").append (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | edge n =>
      exact ((((((((head_append "c43-r1-edge[west," (hmem 5)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append ",").append
          (toString n.val)).append "]").append "#").append
          (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
    | arrive =>
      exact ((((((head_append "c43-r1-reset-arrive[" (hmem 6)
          (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p)).append "]").append
          "#").append (Tile.Construction.Passes.Delay.WestSpelling.keySpell k)).append "~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu))
  | _ => cases hg

private theorem retained_seam_sep : ∀ p ∈ Tile.Construction.Family.OwnedFamHeads.seamStems,
    Tile.Construction.Family.OwnedCore.Sep p retainedHeads := by decide

private theorem grammar_retained_empty {P : List String}
    {k : Tile.Construction.Labels.Inventory.Fam}
    (hG : Tile.Construction.Family.OwnedCore.StemGrammar P
        (Tile.Construction.Family.OwnedCore.Inv.family k))
    (hsep : ∀ p ∈ P, Tile.Construction.Family.OwnedCore.Sep p retainedHeads)
    (g : Label) (hg : RetainedQuery g) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp ht
  exact Tile.Construction.Family.OwnedFamHeads.free_installed_of_grammar hG hsep retained_seam_sep
    t hs e _ hf (retained_head g hg r)

/-- All original catalogue constructors handled by the existing fine source
stem grammars. Q6E, Z10B and the composite F family are deliberately handled
by their precise source serializers instead of their coarser head catalogues. -/
theorem catalog_retained_empty (k : Tile.Construction.Labels.Inventory.Fam)
    (hk : match k with | .f _ | .q6e _ | .z10b _ => False | _ => True)
    (g : Label) (hg : RetainedQuery g) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  cases k with
  | bgate j => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.bgate_grammar
                  j) (by stem_sep) g hg r e
  | bgateSide s j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.bgateSide_grammar s j)
          (by stem_sep) g hg r e
  | cbp s => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamCbp.cbp_grammar s)
              (by stem_sep) g hg r e
  | cdprime j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.cdprime_grammar j)
          (by stem_sep) g hg r e
  | drp j => exact grammar_retained_empty (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar
              j) (by stem_sep) g hg r e
  | fan s => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.fan_grammar s)
              (by stem_sep) g hg r e
  | fup s => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.fup_grammar s)
              (by stem_sep) g hg r e
  | leg j => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.leg_grammar j)
              (by stem_sep) g hg r e
  | originGate j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.originGate_grammar j)
          (by stem_sep) g hg r e
  | originProbeRace j => exact grammar_retained_empty
                          (Tile.Construction.Family.OwnedFamGroupA.originProbeRace_grammar j)
                          (by stem_sep) g hg r e
  | originRetCd j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.originRetCd_grammar j)
          (by stem_sep) g hg r e
  | originSeal j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar j)
          (by stem_sep) g hg r e
  | q6d j => exact grammar_retained_empty (Tile.Construction.Family.ProbeTailOwnForeign.q6d_grammar
              j) (by stem_sep) g hg r e
  | q6eStitch j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupB.q6eStitch_grammar j)
          (by stem_sep) g hg r e
  | race55 j => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupB.race55_grammar
                  j) (by stem_sep) g hg r e
  | ret j => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamRet.ret_grammar j)
              (by stem_sep) g hg r e
  | retSide s j =>
      exact grammar_retained_empty (Tile.Construction.Family.OwnedFamRet.retSide_grammar s j)
          (by stem_sep) g hg r e
  | seed => exact grammar_retained_empty (Tile.Construction.Family.OwnedFamGroupB.seed_grammar)
              (by stem_sep) g hg r e
  | f j | q6e j | z10b j => cases hk


private theorem side_apart (s : String) (side : Fin 4) :
    Apart (Tile.Construction.Labels.SourceSpell.side s side) := by
  intro g hg j k he
  obtain ⟨stem,mu,hmode⟩:=route_mode g hg
  rw [query_frame g hg,
      hmode,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at he
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_side stem mu s j k side he

/-- Structural Q6E uses exact closed source labels or the actual side0 tag;
its coarse edge/reset head catalogue is intentionally not used. -/
theorem q6e_old_retained_empty (j r : Fin 4) (g : Label) (hg : RetainedQuery g)
    (e : Direction 3) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp hs
  obtain ⟨u,hu,d,a,ha,he⟩:=Tile.Construction.Prefix.EvenSourceLabels.family_face j i e _ hf
  have he' : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
      r=Tile.Construction.Labels.SourceSpell.frame a j := by
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using he
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed u hu d a ha with hc | ⟨b,rfl⟩
  · exact closed_apart a hc g (retained_route g hg) r j he'
  · have hside : b++"#side0"=Tile.Construction.Labels.SourceSpell.side b (0 : Fin 4) := by
      simp
          [Tile.Construction.Labels.SourceSpell.side,
          Tile.Construction.Labels.SourceSpell.suffix]; rfl
    rw [hside] at he'
    exact side_apart b 0 g (retained_route g hg) r j he'

open Tile.Construction.Prefix.EvenSourceLabels

private theorem query_first (g : Label) (hg : RouteQuery g) :
    (Tile.Construction.Passes.Delay.Spelling.spell g).toList[0]?=some 'c' := by
  cases g with
  | route mu p k port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    all_goals decide
  | west w =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    cases w.port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    all_goals decide
  | _ => cases hg

private theorem nonC_apart (s : String) (c : Char) (hc : c≠'c')
    (hs : s.toList[0]?=some c) : Apart s := by
  apply apart_of_char s 0 c _ hs
  exact fun g hg=>⟨'c',Ne.symm hc,query_first g hg⟩

private theorem apart_union {F G : Tile.Construction.Family.Family String}
    (hF : F.FaceLabelsIn (fun _ l=>Apart l))
    (hG : G.FaceLabelsIn (fun _ l=>Apart l)) :
    (F.union G).FaceLabelsIn (fun _ l=>Apart l) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

private theorem apart_of_stock {F : Tile.Construction.Family.Family String}
    (hF : ∀t∈F.stock,TileApart t) : F.FaceLabelsIn (fun _ l=>Apart l) :=
  fun i e l h=>hF _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l h

open Tile.Construction.Prefix.EvenSourceLabels in
private theorem q6_closed (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Tile.Construction.Prefix.EvenSourceLabels.Closed (Tile.Construction.Prefix.Spelling.labelSpell
        l) := by
  cases l with
  | north port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell,Tile.Construction.Prefix.Spelling.northBase]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by closed_lit)
  | guide p s port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by closed_lit)
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    first | closed_lit | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                            (by closed_lit)

theorem z10_seed_apart : Tile.Construction.FrameZero.Seed.family.FaceLabelsIn
    (fun _ l=>Apart l) := by
  have leg (l : Tile.Construction.Labels.LegSource.Label) :
      Apart (Tile.Construction.Labels.LegSource.spell l) := by
    cases l <;> (try (rename_i b; cases b)) <;>
      apply apart_namespace _ 'd' (by decide) (by decide) <;>
      simp [Tile.Construction.Labels.LegSource.spell,String.toList_append]
  have root : Apart Tile.Construction.FrameZero.Seed.privateRootGlue := by
    apply nonC_apart _ 'D' (by decide)
    dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
    apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  apply apart_of_stock
  intro t ht e l hl
  have fromLeg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e=some l) : Apart l := by
    obtain ⟨m,rfl⟩:=Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩:=(Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset,List.mem_map] at hc
    obtain ⟨r,_,rfl⟩:=hc
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile,Tile.Construction.Family.FamiliesSmall.mk,xm,
          xp,ym,yp,zm] at hl
    all_goals (subst hl; exact root)

theorem z10_drop_apart : Tile.Construction.FrameZero.Drop.family.FaceLabelsIn
    (fun _ l=>Apart l) := by
  have prefixed (g : String) : Apart (Tile.Construction.Prefix.DropSource.prefixLabel "DRP7"
      g) := by
    unfold Tile.Construction.Prefix.DropSource.prefixLabel
    split_ifs
    · apply apart_namespace _ 'D' (by decide) (by decide)
      simp [String.toList_append]
    · apply nonC_apart _ 'D' (by decide)
      simp [String.toList_append]
  have bridge (g : String) (k : Nat) : Apart (Tile.Construction.Prefix.DropSource.bridgeLabel g
      k) := by
    apply nonC_apart _ 'D' (by decide)
    simp [Tile.Construction.Prefix.DropSource.bridgeLabel,String.toList_append]
  have launch : Apart (Tile.Construction.Labels.DRPString.oldLaunch false) :=
    closed_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; simp only
                        [Tile.Construction.Labels.DRPString.oldLaunch,Bool.false_eq_true,
                        ite_false]; closed_lit)
  have port : Apart Tile.Construction.Labels.DRPString.portLabel :=
    closed_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp only
                        [Tile.Construction.Labels.DRPString.portLabel]; closed_lit)
  have privateLabel (g : String) : Apart ("DRP7_Q6SER_PRIVATE:"++g) := by
    apply nonC_apart _ 'D' (by decide)
    simp [String.toList_append]
  apply apart_union
  · apply apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
      (fun g hg=>hn (hg ▸ prefixed g))
      (fun g k hg=>hn (hg ▸ bridge g k))
      (fun hg=>hn (hg ▸ launch))] at hm
    exact Finset.notMem_empty _ hm
  · apply apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
      (fun hg=>hn (hg ▸ port))
      (fun g hg=>hn (hg ▸ privateLabel g))] at hm
    exact Finset.notMem_empty _ hm

private theorem z10_working_apart (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3) (l : String) (hl : Tile.Construction.Prefix.WorkingReset.faces r e=some l) :
        Apart l := by
  rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e l hl with
      ⟨m,rfl⟩ | rfl | rfl
  · exact closed_apart _ (Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
      (by closed_lit))
  · exact closed_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp only
                              [Tile.Construction.Prefix.WorkingReset.resetEntry]; closed_lit)
  · exact closed_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp only
                              [Tile.Construction.Prefix.WorkingReset.returnEntry]; closed_lit)

private theorem z10_return_apart (p : Tile.Construction.Prefix.Return.Port) :
    Apart (Tile.Construction.Prefix.Return.spell p) := by
  apply closed_apart
  change Tile.Construction.Prefix.EvenSourceLabels.Closed _
  cases p <;> dsimp only [Tile.Construction.Prefix.Return.spell,Tile.Construction.Prefix.Return.lab]
  all_goals first | closed_lit | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                  (by closed_lit)

private theorem z10_seal_apart (p : Tile.Construction.Prefix.SealLN.Port) :
    Apart (Tile.Construction.Prefix.SealLN.spell p) := by
  apply closed_apart
  change Tile.Construction.Prefix.EvenSourceLabels.Closed _
  cases p with
  | launch => exact (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell,Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    first | closed_lit | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                            (by closed_lit)

theorem z10_core_apart : Tile.Construction.FrameZero.Core.coreFamily.FaceLabelsIn
    (fun _ l=>Apart l) := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_apart _ (q6_closed m)
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e=some l at h
    rw [←hr] at h
    exact z10_working_apart r e l h
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_return_apart m
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_seal_apart m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e=some l at h
    have base : ∀f m,(Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f=some m→Apart
        m := by
      intro f m hm
      obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
      exact closed_apart _ (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped a).2
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m,hm,rfl⟩:=Option.map_eq_some_iff.mp h
        obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
        exact side_apart _ 0
      · exact base e l h
    · exact base e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_apart _ (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped m).2

/-- All original Z10B source generators retain either a private namespace,
a closing bracket, or the literal side0 tag. -/
theorem z10b_retained_empty (j r : Fin 4) (g : Label) (hg : RetainedQuery g) (e : Direction 3) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp hs
  obtain ⟨a,ha,he⟩:=Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e _ hf
  have hAway : Apart a := by
    rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact z10_seed_apart i _ a hi
    · exact z10_drop_apart i _ a hi
    · exact z10_core_apart i _ a hi
  apply hAway g (retained_route g hg) r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using he.symm


private theorem key_has_Y (k : DKey) : 'Y' ∈ (Tile.Construction.Passes.Delay.WestSpelling.keySpell
    k).toList := by
  cases k <;> simp [Tile.Construction.Passes.Delay.WestSpelling.keySpell,String.toList_append]

private theorem query_has_Y (g : Label) (hg : RouteQuery g) :
    'Y' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  obtain ⟨a,k,tail,_,he⟩:=query_parts g hg
  rw [he]
  simp only [String.toList_append,List.mem_append]
  exact Or.inl (Or.inr (key_has_Y k))

private theorem noY_nat (n : Nat) : 'Y' ∉ (toString n).toList := by
  intro h
  have digits : 'Y' ∈ Nat.toDigits 10 n := by simpa using h
  have hd:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'Y' digits
  contradiction

private theorem noY_frame (s : String) (hs : 'Y'∉s.toList) (j : Fin 4) :
    'Y'∉(Tile.Construction.Frames.Frozen.label j s).toList := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append,List.mem_append,not_or]
    exact ⟨hs,⟨by decide,noY_nat j.val⟩⟩

private theorem lft_source_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : TileApart t := by
  intro e l hf
  obtain ⟨d,ho,_⟩:=Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  have hr : ∃d,Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft l d := by
    by_cases he : e=d
    · subst e; exact ⟨_,ho.1 l hf⟩
    · exact ⟨_,ho.2 e l hf he⟩
  obtain ⟨d,hd⟩:=hr
  have clean : 'Y'∉l.toList := Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'Y'
      (Or.inr rfl) hd
  intro g hg r j he
  have hy : 'Y'∈(Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
      r).toList := by
    rw [query_frame g hg,Tile.Construction.Labels.SourceSpell.frame,
        Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (query_has_Y g hg)
  apply noY_frame l clean j
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,←he]
  exact hy

/-- Both actual native LIFT1 and all emitted COPY source tiles are excluded
by their checked all-face Y-free serializer; the DLY key retains its literal Y. -/
theorem lft_retained_empty (j r : Fin 4) (g : Label) (hg : RetainedQuery g) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Passes.Lift.Lft1ComponentOrient.lft_component_stock] at hs
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hs
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hf
  obtain ⟨a,ha,he⟩:=Option.map_eq_some_iff.mp hf
  apply lft_source_apart u hu _ a ha g (retained_route g hg) r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using he.symm

/-- Operational north spelling determines the original typed label and
its actual tag frame. The intrinsic TRAVEL gate remains a separate source. -/
private theorem dly_lo_preimage (a : Label) (mu : Mode) (p : Parity) (state : DState)
    (n : Nat) (j r : Fin 4)
    (equal : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j=
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state n)) r) :
    a=.north mu (.lo p state n) ∧ j=r := by
  have hr : Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell a).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell a).2+j)=
      Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell (.north mu (.lo p state n))).1,
        (Tile.Construction.Family.F0DelayTagged.taggedSpell (.north mu (.lo p state n))).2+r) :=
            equal
  obtain ⟨base,frame⟩:=Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _
      _ _
    (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell a)
    (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell (.north mu (.lo p state n)))
        hr
  have typed : a=.north mu (.lo p state n) := by
    cases a with
    | gate nu q =>
      have closed : Tile.Construction.Labels.SourceLabelGrammar.Closed
          (Tile.Construction.Family.F0DelayTagged.gateBase nu q) := by
        unfold Tile.Construction.Family.F0DelayTagged.gateBase
        rw [show (",3]]]" : String)=",3]]"++"]" from rfl,← String.append_assoc]
        exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed _
      have ne:=Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed
        (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p state n)) mu _ closed 0 0
      apply False.elim
      apply ne
      rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
      exact congrArg (fun x=>Tile.Construction.Labels.SourceSpell.frame x 0) base.symm
    | north nu port =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
            (.lo p state n) base
    | guide nu q next port =>
                        exact
                            Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage
                            _ mu (.lo p state n) base
    | excursion nu q key port =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
            (.lo p state n) base
    | resetStart nu q key =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
            (.lo p state n) base
    | west w => exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
                    (.lo p state n) base
    | route nu q key port =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ mu
            (.lo p state n) base
  subst a
  exact ⟨rfl,by simpa only [Tile.Construction.Family.F0DelayTagged.taggedSpell,Prod.snd,zero_add]
                  using frame⟩

/-- Full native receiver and matching physical frame for the final head
port, prior to the foreign-generator and repair-stock folds. -/
private theorem dly_lo_component_fibre (mu : Mode) (p : Parity) (state : DState)
    (j r : Fin 4) (t : PhysicalTile 3 String) :
    t∈(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r)) ↔
    j=r ∧ t=Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
        (Tile.Construction.Passes.Delay.Driver.luTile mu p state) := by
  constructor
  · intro member
    obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
    obtain ⟨u,hu,rfl⟩:=(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
        stock
    rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
    obtain ⟨g,hg,spell⟩:=Option.map_eq_some_iff.mp face
    obtain ⟨rfl,rfl⟩:=dly_lo_preimage g mu p state 3 j r spell
    have rz : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm zm=zm := by
      apply ((Tile.Construction.Family.FrameAction.standard String).rotDir j).injective
      rw [Equiv.apply_symm_apply]
      exact (show (Tile.Construction.Family.FrameAction.standard String).rotDir j zm=zm from by
        have h:=Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite j zp
        rw [Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp] at h
        exact h).symm
    rw [rz] at hg
    have native:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu,hg⟩
    rw [Tile.Construction.Passes.Delay.ExitReceivers.delayFamily_launch_fibre] at native
    have equal:=Finset.mem_singleton.mp native
    exact ⟨rfl,congrArg (Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j) equal⟩
  · rintro ⟨rfl,rfl⟩
    have native : Tile.Construction.Passes.Delay.Driver.luTile mu p state∈
        Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre zm
            (some (.north mu (.lo p state 3))) := by
      rw [Tile.Construction.Passes.Delay.ExitReceivers.delayFamily_launch_fibre]
      exact Finset.mem_singleton_self _
    obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp native
    refine Tile.Construction.Family.Family.mem_fibre.mpr
        ⟨(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j _).mpr ⟨_,stock,rfl⟩,
        ?_⟩
    have rz : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm zm=zm := by
      apply ((Tile.Construction.Family.FrameAction.standard String).rotDir j).injective
      rw [Equiv.apply_symm_apply]
      have h:=Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite j zp
      rw [Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp] at h
      exact h.symm
    rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,rz,face]
    rfl


private abbrev Lo3Apart (s : String) : Prop :=
  ∀(mu : Mode)(p : Parity)(state : DState)(r j : Fin 4),
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        r≠Tile.Construction.Labels.SourceSpell.frame s j
private abbrev Lo3TileApart (t : PhysicalTile 3 String) : Prop :=
  ∀e l,t e=some l→Lo3Apart l

private theorem lo3_frame (mu : Mode) (p : Parity) (state : DState) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        j=
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.NorthSpelling.spell
          mu (.lo p state 3)) j := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
    Tile.Construction.Family.F0DelayTagged.taggedSpell]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j

private theorem lo3_has_Y (mu : Mode) (p : Parity) (state : DState) :
    'Y'∈(Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p state 3)).toList := by
  obtain ⟨tail,equal⟩:=Tile.Construction.Passes.Delay.DepositCatalogSources.sourcePrefix_factor _ _
      (Tile.Construction.Passes.Delay.DepositFBoundary.dly_state_prefix state)
  have stateY : 'Y'∈(Tile.Construction.Passes.Delay.Control.stateName state).toList := by
    rw [equal,String.toList_append]
    exact List.mem_append_left _ (by decide)
  have sourceY : 'Y'∈(Tile.Construction.Passes.Delay.Control.sourceStateName p state).toList := by
    unfold Tile.Construction.Passes.Delay.Control.sourceStateName
    rw [String.toList_append]
    exact List.mem_append_right _ stateY
  unfold Tile.Construction.Passes.Delay.NorthSpelling.spell
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell
    Tile.Construction.Passes.Delay.NorthSpelling.northBase
  simp only [String.toList_append,List.mem_append]
  tauto

private theorem lo3_has_tilde (mu : Mode) (p : Parity) (state : DState) :
    '~'∈(Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p state 3)).toList := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.spell
  simp only [String.toList_append,List.mem_append]
  exact Or.inl (Or.inr (by decide))

private theorem noTilde_nat (n : Nat) : '~'∉(toString n).toList := by
  intro h
  have digit:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n '~' (by simpa using h)
  exact (by decide : ('~' : Char).isDigit≠true) digit

private theorem noTilde_frame (s : String) (hs : '~'∉s.toList) (j : Fin 4) :
    '~'∉(Tile.Construction.Frames.Frozen.label j s).toList := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append,List.mem_append,not_or]
    exact ⟨hs,⟨by decide,noTilde_nat j.val⟩⟩

private theorem noTilde_lo3_apart (s : String) (hs : '~'∉s.toList) : Lo3Apart s := by
  intro mu p state r j equal
  have hq : '~'∈(Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.north mu (.lo p state 3)) r).toList := by
    rw [lo3_frame,Tile.Construction.Labels.SourceSpell.frame,
        Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (lo3_has_tilde mu p state)
  apply noTilde_frame s hs j
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,← equal]
  exact hq

/-- The complete original LIFT1/COPY source has no Y on any occupied face,
while every DLY LO state keeps its literal DLY state field. -/
private theorem lft_lo3_source_apart (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : Lo3TileApart t := by
  intro e l face
  obtain ⟨d,oriented,_⟩:=Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  have receiving : ∃d,Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft l d := by
    by_cases same : e=d
    · subst e
      exact ⟨_,oriented.1 l face⟩
    · exact ⟨_,oriented.2 e l face same⟩
  obtain ⟨d,hd⟩:=receiving
  have clean : 'Y'∉l.toList:=Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'Y'
      (Or.inr rfl) hd
  intro mu p state r j equal
  have hq : 'Y'∈(Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.north mu (.lo p state 3)) r).toList := by
    rw [lo3_frame,Tile.Construction.Labels.SourceSpell.frame,
        Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (lo3_has_Y mu p state)
  apply noY_frame l clean j
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,← equal]
  exact hq

private theorem lft_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState)
    (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [Tile.Construction.Passes.Lift.Lft1ComponentOrient.lft_component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  apply lft_lo3_source_apart u hu _ l hl mu p state r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm

/-- Every actual TDN station and emitted route face retains the checked
mode-free source relation, including its genuine Q6SER final launch. -/
private theorem tdn_lo3_source_apart (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Family.F0Tdn.componentFamily.stock) : Lo3TileApart t := by
  intro e l face
  obtain ⟨d,oriented,_⟩:=Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  have receiving : ∃d,Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn l d := by
    by_cases same : e=d
    · subst e
      exact ⟨_,oriented.1 l face⟩
    · exact ⟨_,oriented.2 e l face same⟩
  obtain ⟨d,hd⟩:=receiving
  exact noTilde_lo3_apart l (Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde hd)

private theorem tdn_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState)
    (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [Tile.Construction.Passes.Tdn.ComponentOrient.tdn_component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  apply tdn_lo3_source_apart u hu _ l hl mu p state r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm


private theorem closed_lo3_apart (s : String) (hs :
    Tile.Construction.Labels.SourceLabelGrammar.Closed s) : Lo3Apart s := by
  intro mu p state r j equal
  rw [lo3_frame,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at equal
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed
    (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p state 3)) mu s hs r j equal

/-- Only the actual receiving zm face is queried. The genuine launch on
zp is retained; no all-face launch exclusion is asserted. -/
private theorem trv_lo3_source_apart (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Travel.TrvFamily.trvFamily.stock) (l : String)
    (face : t zm=some l) : Lo3Apart l := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with station | route
  · obtain ⟨p,s,b,q,hm⟩:=(Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp
      station
    obtain ⟨a,rfl⟩:=Tile.Construction.Passes.Delay.TrvStationExclusion.station_face_closed p s b q t
        hm zm l face
    exact closed_lo3_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed
        _)
  · rcases Tile.Construction.Travel.TrvComponentOrient.route_cases t route with ⟨p,key,role,rfl⟩ | ⟨p,key,rfl⟩
    · simp only [Tile.Construction.Travel.TrvComponentOrient.roleTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel] at face
      obtain ⟨pi,hpi,rfl⟩:=Option.map_eq_some_iff.mp face
      have notLaunch : pi≠Tile.Construction.Family.SelectKeyedRoute.Port.launch := by
        intro equal
        subst pi
        rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role role) zm .launch hpi with
            ⟨equal,_⟩ | equal
        · cases equal
        · exact (by decide : (zm : Direction 3)≠zp) equal
      exact noTilde_lo3_apart _ (Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p key pi
          notLaunch)
    · have empty : Tile.Construction.Travel.TrvComponentOrient.tail0Tile p key zm=none := by
        simp only [Tile.Construction.Travel.TrvComponentOrient.tail0Tile,
            Tile.Construction.Passes.Lift.Lift1J.relabel,Tile.Construction.Travel.J.tail0RL]
        rfl
      rw [empty] at face
      cases face

private theorem frozen_symm_zm (j : Fin 4) : (Tile.Construction.Family.FrameAction.dirPerm
    (Tile.Construction.Native.QT.rhoPow j.val)).symm zm=zm := by
  fin_cases j <;> rfl

private theorem trv_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [Tile.Construction.Frames.Frozen.tile_apply,frozen_symm_zm] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  apply trv_lo3_source_apart u hu l hl mu p state r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm


private theorem lo3_char7 (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p state 3)).toList[7]?=some
        'n' := by
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

private theorem avoid_lo3_apart (s : String) (hs : AvoidAt s 7 'n') : Lo3Apart s := by
  intro mu p state r j equal
  obtain ⟨c,ne,hc⟩:=hs
  have h1:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ r 7 'n'
      (lo3_char7 mu p state)
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j 7 c hc
  rw [lo3_frame] at equal
  rw [equal,h2] at h1
  exact ne (Option.some.inj h1)

private theorem tdm_routeLabel_lo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (family : String) (fields : List String)
    (hf : AvoidAt ("c43-r1-"++family) 7 'n') :
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j mu family fields) := by
  apply avoid_lo3_apart
  unfold Tile.Construction.Passes.Tdm.RouteFamily.routeLabel
      Tile.Construction.Passes.Tdm.RouteFamily.keyed Tile.Construction.Passes.Tdm.Core.modeSpell
  repeat (first | assumption | apply avoid_append)

private theorem tdm_private_lo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) :
    (∀ n, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.tailEdge j mu p n)) ∧
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.tailFork j mu p) ∧
    (∀ first, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mu p first)) ∧
    (∀ first n, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge j mu p first n)) ∧
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.westIn j mu p) ∧
    (∀ n, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.westEdge j mu p n)) ∧
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.westArrive j mu p) ∧
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.upperStart j mu p) ∧
    (∀ n, Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.headEdge j mu p n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros
  all_goals apply tdm_routeLabel_lo3
  all_goals first | exact ⟨'e',by decide,by decide⟩ | exact ⟨'r',by decide,by decide⟩

private theorem tdm_reset_lo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) :
    Lo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j mu p) := by
  apply avoid_lo3_apart
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
      Tile.Construction.Passes.Tdm.Core.modeSpell]
  repeat apply avoid_append
  exact ⟨'r',by decide,by decide⟩

private theorem tdm_shear_lo3 (crossed : String) (k : Nat) :
    Lo3Apart (Tile.Construction.Family.F0Tdm.shearSpelling crossed k) := by
  apply avoid_lo3_apart
  dsimp only [Tile.Construction.Family.F0Tdm.shearSpelling]
  repeat apply avoid_append
  exact ⟨'s',by decide,by decide⟩

private abbrev ZLo3Apart (t : PhysicalTile 3 String) : Prop :=
  ∀l,t zm=some l→Lo3Apart l

private theorem serial_zlo3 (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String) (edge : Nat→String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Lo3Apart incoming) (hedge : ∀n,Lo3Apart (edge n))
    (hg : d≠zm ∨ Lo3Apart g) :
    ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
        (some (d,g)) i) := by
  intro l face
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at face
  split_ifs at face <;> simp_all <;>
    first | assumption | (subst face; exact hedge _) | (obtain ⟨_,rfl⟩:=face; exact hedge _)

private theorem tdm_role_zlo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (role : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j mu p role) := by
  obtain ⟨hTE,hTF,hLS,hLE,hWI,hWE,hWA,hUS,hHE⟩:=tdm_private_lo3 j mu p
  have hR:=tdm_reset_lo3 j mu p
  cases role with
  | tail i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
    exact serial_zlo3 _ _ _ _ _ _ _ hR hTE (Or.inr hTF)
  | tailFork =>
    intro l face
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at face
    have equal : Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mu p true=l := by
      simpa only [if_neg (by decide : (zm : Direction 3)≠xp),if_pos rfl,ite_true,Option.some.injEq]
          using face
    rw [← equal]
    exact hLS true
  | lowerFirst i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
    exact serial_zlo3 _ _ _ _ _ _ _ (hLS true) (hLE true) (Or.inr hWI)
  | lowerMiddle i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
    exact serial_zlo3 _ _ _ _ _ _ _ (hLS false) (hLE false) (Or.inr hWI)
  | west i =>
    intro l face
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile,
      if_neg (by decide : (zm : Direction 3)≠xp),if_neg (by decide : (zm : Direction 3)≠xm)] at face
    cases face
  | middleFork =>
    intro l face
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at face
    have equal : Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mu p false=l := by
      simpa only [if_neg (by decide : (zm : Direction 3)≠xp),if_pos rfl,ite_true,Option.some.injEq]
          using face
    rw [← equal]
    exact hLS false
  | head i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.headTile]
    exact serial_zlo3 _ _ _ _ _ _ _ hUS hHE (Or.inl (by decide))

private theorem zlo3_with_some {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : ZLo3Apart t) (hg : Lo3Apart g) :
    ZLo3Apart (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro l face
  simp only [Tile.Construction.Family.F0Tdm.withFace] at face
  split_ifs at face
  · cases face; exact hg
  · exact ht l face
private theorem zlo3_with_none {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : ZLo3Apart t) : ZLo3Apart (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro l face
  simp only [Tile.Construction.Family.F0Tdm.withFace] at face
  split_ifs at face
  exact ht l face
private theorem zlo3_ite {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : ZLo3Apart a) (hb : ZLo3Apart b) : ZLo3Apart (if c then a else b) := by
  split <;> assumption
private theorem tdm_shear_zlo3 (crossed : String) (k : Nat) (i o : Direction 3) :
    ZLo3Apart (Tile.Construction.Family.F0Tdm.shearBridgeTile crossed k i o) := by
  intro l face
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at face
  split_ifs at face <;> cases face <;> exact tdm_shear_lo3 _ _

private theorem tdm_base_zlo3 (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (role : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    ZLo3Apart (Tile.Construction.Passes.Tdm.RouteShear.baseTile j mu p role) := by
  have hr:=tdm_role_zlo3 j mu p
  have hLF : ∀i,ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j mu p true i) :=
      fun i=>hr (.lowerFirst i)
  have hLM : ∀i,ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j mu p false i) :=
      fun i=>hr (.lowerMiddle i)
  have hH : ∀i,ZLo3Apart (Tile.Construction.Passes.Tdm.RouteFamily.headTile j mu p i) :=
      fun i=>hr (.head i)
  cases role <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
      Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
    Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _ | exact hLM _ | exact hH _ | exact hr _ | exact tdm_shear_lo3 _ _
      | apply zlo3_ite | apply zlo3_with_none | apply zlo3_with_some)

private theorem tdm_route_zlo3 (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : ZLo3Apart t := by
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp ht
  change ZLo3Apart (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base role => exact tdm_base_zlo3 _ _ _ role
  | bridge c k =>
    simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
    unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
    split <;> exact zlo3_ite (tdm_shear_zlo3 _ _ _ _) (tdm_shear_zlo3 _ _ _ _)


private def lo3Heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kDLY.","c43-r1-north[north17[base,lo[o,o:kDLY."]

private theorem lo3_head (mu : Mode) (p : Parity) (state : DState) (j : Fin 4) :
    Tile.Construction.Family.OwnedCore.HeadIn lo3Heads
      (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) j) := by
  rw [lo3_frame]
  apply Tile.Construction.Family.OwnedCore.HeadIn.append
  obtain ⟨tail,ht⟩:=Tile.Construction.Passes.Delay.DepositCatalogSources.sourcePrefix_factor _ _
      (Tile.Construction.Passes.Delay.DepositFBoundary.dly_state_prefix state)
  have he : (Parity.even == Parity.even)=true := rfl
  have ho : (Parity.odd == Parity.even)=false := rfl
  cases p with
  | even =>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    simp only [Tile.Construction.Passes.Delay.Control.sourceStateName,he,↓reduceIte,ht,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
    apply Tile.Construction.Family.OwnedCore.HeadIn.of_stemIn
    refine ⟨"c43-r1-north[north17[base,lo[e,e:kDLY.",by simp [lo3Heads],
        tail++",3]]]~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu,?_⟩
    simp only [String.append_assoc]
    rfl
  | odd =>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    simp only [Tile.Construction.Passes.Delay.Control.sourceStateName,ho,↓reduceIte,ht,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
    apply Tile.Construction.Family.OwnedCore.HeadIn.of_stemIn
    refine ⟨"c43-r1-north[north17[base,lo[o,o:kDLY.",by simp [lo3Heads],
        tail++",3]]]~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu,?_⟩
    simp only [String.append_assoc]
    rfl

private theorem lo3_seam_sep : ∀p∈Tile.Construction.Family.OwnedFamHeads.seamStems,
    Tile.Construction.Family.OwnedCore.Sep p lo3Heads := by decide

private theorem grammar_lo3_empty {P : List String} {k : Tile.Construction.Labels.Inventory.Fam}
    (grammar : Tile.Construction.Family.OwnedCore.StemGrammar P
        (Tile.Construction.Family.OwnedCore.Inv.family k))
    (sep : ∀p∈P,Tile.Construction.Family.OwnedCore.Sep p lo3Heads)
    (mu : Mode) (p : Parity) (state : DState) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  exact Tile.Construction.Family.OwnedFamHeads.free_installed_of_grammar grammar sep lo3_seam_sep
    t stock e _ face (lo3_head mu p state r)

private theorem catalog_lo3_empty (k : Tile.Construction.Labels.Inventory.Fam)
    (hk : match k with | .f _ | .q6e _ | .z10b _ => False | _ => True)
    (mu : Mode) (p : Parity) (state : DState) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  cases k with
  | bgate j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.bgate_grammar j)
                  (by stem_sep) mu p state r e
  | bgateSide s j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.bgateSide_grammar s j)
          (by stem_sep) mu p state r e
  | cbp s => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamCbp.cbp_grammar s)
              (by stem_sep) mu p state r e
  | cdprime j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.cdprime_grammar j)
                  (by stem_sep) mu p state r e
  | drp j => exact grammar_lo3_empty (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j)
              (by stem_sep) mu p state r e
  | fan s => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.fan_grammar s)
              (by stem_sep) mu p state r e
  | fup s => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.fup_grammar s)
              (by stem_sep) mu p state r e
  | leg j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.leg_grammar j)
              (by stem_sep) mu p state r e
  | originGate j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.originGate_grammar j)
          (by stem_sep) mu p state r e
  | originProbeRace j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.originProbeRace_grammar j)
          (by stem_sep) mu p state r e
  | originRetCd j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.originRetCd_grammar j)
          (by stem_sep) mu p state r e
  | originSeal j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar j)
          (by stem_sep) mu p state r e
  | q6d j => exact grammar_lo3_empty (Tile.Construction.Family.ProbeTailOwnForeign.q6d_grammar j)
              (by stem_sep) mu p state r e
  | q6eStitch j =>
      exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupB.q6eStitch_grammar j)
          (by stem_sep) mu p state r e
  | race55 j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupB.race55_grammar j)
                  (by stem_sep) mu p state r e
  | ret j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamRet.ret_grammar j)
              (by stem_sep) mu p state r e
  | retSide s j => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamRet.retSide_grammar s
                      j) (by stem_sep) mu p state r e
  | seed => exact grammar_lo3_empty (Tile.Construction.Family.OwnedFamGroupB.seed_grammar)
              (by stem_sep) mu p state r e
  | f j | q6e j | z10b j => cases hk

private theorem side_lo3_apart (s : String) (side : Fin 4) :
    Lo3Apart (Tile.Construction.Labels.SourceSpell.side s side) := by
  intro mu p state r j equal
  rw [lo3_frame,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at equal
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_side
    (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p state 3)) mu s r j side equal

private theorem q6e_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState)
    (e : Direction 3) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp stock
  obtain ⟨u,hu,d,a,ha,equal⟩:=Tile.Construction.Prefix.EvenSourceLabels.family_face j i e _ face
  have rendered : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.north mu (.lo p state 3)) r=Tile.Construction.Labels.SourceSpell.frame a j := by
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using equal
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed u hu d a ha with closed | ⟨b,rfl⟩
  · exact closed_lo3_apart a closed mu p state r j rendered
  · have side : b++"#side0"=Tile.Construction.Labels.SourceSpell.side b (0 : Fin 4) := by
      simp
          [Tile.Construction.Labels.SourceSpell.side,
          Tile.Construction.Labels.SourceSpell.suffix];rfl
    rw [side] at rendered
    exact side_lo3_apart b 0 mu p state r j rendered


private theorem tdm_source_zlo3 (t : PhysicalTile 3 String)
    (ht : t∈Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) : ZLo3Apart t := by
  have hStation (hs : t∈Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock ∨
      t∈Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock ∨
      t∈Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : ZLo3Apart t := by
    obtain ⟨jm,mu,p,b,en,hen,rfl⟩:=Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t hs
    have oriented:=Tile.Construction.Passes.Tdm.LabelDir.station_oriented jm mu p b en hen
    intro l face
    have receiving : ∃d,Tile.Construction.Passes.Tdm.LabelDir.RecvM l d := by
      by_cases same : zm=en.ind
      · rw [same] at face
        exact ⟨_,oriented.1 l face⟩
      · exact ⟨_,oriented.2 zm l face same⟩
    obtain ⟨d,jm',mu',gamma,canonical,rfl,_⟩:=receiving
    intro nu p' state r k
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne
        (.north nu (.lo p' state 3)) jm' mu' gamma canonical r k
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((station | guide) | fork) | route
  · exact hStation (Or.inl station)
  · exact hStation (Or.inr (Or.inl guide))
  · exact hStation (Or.inr (Or.inr fork))
  · exact tdm_route_zlo3 t route

private theorem tdm_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  have faces : (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).FaceLabelsIn
      (fun e s=>e=zm→∃a,Lo3Apart a ∧ Tile.Construction.Labels.SourceSpell.frame a j=s) := by
    intro i e s face he
    subst e
    change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
          (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i))) zm=some s at face
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
        Tile.Construction.Frames.Frozen.tile_apply,frozen_symm_zm] at face
    obtain ⟨a,ha,equal⟩:=Option.map_eq_some_iff.mp face
    exact ⟨a,tdm_source_zlo3 _ (Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Tdm.PassFamily.componentFamily i) a ha,
      by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
          equal⟩
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn faces zm _
  intro occupied
  obtain ⟨a,away,equal⟩:=occupied rfl
  exact away mu p state r j equal.symm


private theorem lo3_first (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p state 3)).toList[0]?=some
        'c' := by
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

private theorem nonC_lo3_apart (s : String) (c : Char) (hc : c≠'c')
    (hs : s.toList[0]?=some c) : Lo3Apart s := by
  intro mu p state r j equal
  rw [lo3_frame] at equal
  have h1:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ r 0 'c'
      (lo3_first mu p state)
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j 0 c hs
  rw [equal,h2] at h1
  exact hc (Option.some.inj h1)

private theorem namespace_lo3_apart (s : String) (c : Char) (hc : c≠'n')
    (hs : s.toList[7]?=some c) : Lo3Apart s :=
  avoid_lo3_apart s ⟨c,hc,hs⟩

private theorem lo3_apart_union {F G : Tile.Construction.Family.Family String}
    (hF : F.FaceLabelsIn (fun _ l=>Lo3Apart l))
    (hG : G.FaceLabelsIn (fun _ l=>Lo3Apart l)) :
    (F.union G).FaceLabelsIn (fun _ l=>Lo3Apart l) := by
  intro i e l face
  cases i with
  | inl i => exact hF i e l face
  | inr i => exact hG i e l face

private theorem lo3_apart_of_stock {F : Tile.Construction.Family.Family String}
    (hF : ∀t∈F.stock,Lo3TileApart t) : F.FaceLabelsIn (fun _ l=>Lo3Apart l) :=
  fun i e l face=>hF _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l face
private theorem z10_seed_lo3_apart : Tile.Construction.FrameZero.Seed.family.FaceLabelsIn
    (fun _ l=>Lo3Apart l) := by
  have leg (l : Tile.Construction.Labels.LegSource.Label) :
      Lo3Apart (Tile.Construction.Labels.LegSource.spell l) := by
    cases l <;> (try (rename_i b; cases b)) <;>
      apply namespace_lo3_apart _ 'd' (by decide) <;>
      simp [Tile.Construction.Labels.LegSource.spell,String.toList_append]
  have root : Lo3Apart Tile.Construction.FrameZero.Seed.privateRootGlue := by
    apply nonC_lo3_apart _ 'D' (by decide)
    dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
    apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  apply lo3_apart_of_stock
  intro t ht e l hl
  have fromLeg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e=some l) : Lo3Apart l := by
    obtain ⟨m,rfl⟩:=Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩:=(Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset,List.mem_map] at hc
    obtain ⟨r,_,rfl⟩:=hc
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile,Tile.Construction.Family.FamiliesSmall.mk,xm,
          xp,ym,yp,zm] at hl
    all_goals (subst hl; exact root)

private theorem z10_drop_lo3_apart : Tile.Construction.FrameZero.Drop.family.FaceLabelsIn
    (fun _ l=>Lo3Apart l) := by
  have prefixed (g : String) : Lo3Apart (Tile.Construction.Prefix.DropSource.prefixLabel "DRP7"
      g) := by
    unfold Tile.Construction.Prefix.DropSource.prefixLabel
    split_ifs
    · apply namespace_lo3_apart _ 'D' (by decide)
      simp [String.toList_append]
    · apply nonC_lo3_apart _ 'D' (by decide)
      simp [String.toList_append]
  have bridge (g : String) (k : Nat) : Lo3Apart (Tile.Construction.Prefix.DropSource.bridgeLabel g
      k) := by
    apply nonC_lo3_apart _ 'D' (by decide)
    simp [Tile.Construction.Prefix.DropSource.bridgeLabel,String.toList_append]
  have launch : Lo3Apart (Tile.Construction.Labels.DRPString.oldLaunch false) :=
    closed_lo3_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; simp only
                            [Tile.Construction.Labels.DRPString.oldLaunch,Bool.false_eq_true,
                            ite_false]; closed_lit)
  have port : Lo3Apart Tile.Construction.Labels.DRPString.portLabel :=
    closed_lo3_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp only
                            [Tile.Construction.Labels.DRPString.portLabel]; closed_lit)
  have privateLabel (g : String) : Lo3Apart ("DRP7_Q6SER_PRIVATE:"++g) := by
    apply nonC_lo3_apart _ 'D' (by decide)
    simp [String.toList_append]
  apply lo3_apart_union
  · apply lo3_apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
      (fun g hg=>hn (hg ▸ prefixed g))
      (fun g k hg=>hn (hg ▸ bridge g k))
      (fun hg=>hn (hg ▸ launch))] at hm
    exact Finset.notMem_empty _ hm
  · apply lo3_apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
      (fun hg=>hn (hg ▸ port))
      (fun g hg=>hn (hg ▸ privateLabel g))] at hm
    exact Finset.notMem_empty _ hm

private theorem z10_working_lo3_apart (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3) (l : String) (hl : Tile.Construction.Prefix.WorkingReset.faces r e=some l) :
        Lo3Apart l := by
  rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e l hl with
      ⟨m,rfl⟩ | rfl | rfl
  · exact closed_lo3_apart _ (Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
      (by closed_lit))
  · exact closed_lo3_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp
                                  only
                                  [Tile.Construction.Prefix.WorkingReset.resetEntry]; closed_lit)
  · exact closed_lo3_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp
                                  only
                                  [Tile.Construction.Prefix.WorkingReset.returnEntry]; closed_lit)

private theorem z10_return_lo3_apart (p : Tile.Construction.Prefix.Return.Port) :
    Lo3Apart (Tile.Construction.Prefix.Return.spell p) := by
  apply closed_lo3_apart
  change Tile.Construction.Prefix.EvenSourceLabels.Closed _
  cases p <;> dsimp only [Tile.Construction.Prefix.Return.spell,Tile.Construction.Prefix.Return.lab]
  all_goals first | closed_lit | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                  (by closed_lit)

private theorem z10_seal_lo3_apart (p : Tile.Construction.Prefix.SealLN.Port) :
    Lo3Apart (Tile.Construction.Prefix.SealLN.spell p) := by
  apply closed_lo3_apart
  change Tile.Construction.Prefix.EvenSourceLabels.Closed _
  cases p with
  | launch => exact (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell,Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    first | closed_lit | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                            (by closed_lit)

private theorem z10_core_lo3_apart : Tile.Construction.FrameZero.Core.coreFamily.FaceLabelsIn
    (fun _ l=>Lo3Apart l) := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_lo3_apart _ (q6_closed m)
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e=some l at h
    rw [←hr] at h
    exact z10_working_lo3_apart r e l h
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_return_lo3_apart m
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_seal_lo3_apart m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e=some l at h
    have base : ∀f m,(Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f=some m→Lo3Apart
        m := by
      intro f m hm
      obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
      exact closed_lo3_apart _ (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped a).2
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m,hm,rfl⟩:=Option.map_eq_some_iff.mp h
        obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
        exact side_lo3_apart _ 0
      · exact base e l h
    · exact base e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_lo3_apart _ (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped m).2


private theorem z10b_lo3_empty (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState)
    (e : Direction 3) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp stock
  obtain ⟨a,ha,equal⟩:=Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e _
      face
  have away : Lo3Apart a := by
    rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact z10_seed_lo3_apart i _ a hi
    · exact z10_drop_lo3_apart i _ a hi
    · exact z10_core_lo3_apart i _ a hi
  apply away mu p state r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      equal.symm


private theorem prefixFinal_not_lo3 (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (d : Direction 3) (l : Label)
    (final : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a)=some (d,l))
    (mu : Mode) (p : Parity) (state : DState) : l≠.north mu (.lo p state 3) := by
  obtain ⟨ph,bit,first,last,key⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  rw [key] at final
  cases last <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,
      Option.some.injEq,
    Prod.mk.injEq] at final
  all_goals obtain ⟨_,rfl⟩:=final
  all_goals intro equal; cases equal

private theorem prefix_not_lo3 (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length)
        (e : Direction 3) (g : Label)
    (face : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e=some g)
    (mu : Mode) (p : Parity) (state : DState) : g≠.north mu (.lo p state 3) := by
  have hIn : (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key
      a)) : Label)≠.north mu (.lo p state 3) := by
    intro equal; cases equal
  have hEdge (n : Nat) : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a) n≠.north mu (.lo p state 3) := by
    obtain ⟨ph,bit,first,last,key⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
    rw [key,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
    intro equal; cases equal
  obtain hin | hout | hfin:=Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
    (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i e g face
  · obtain ⟨_,equal⟩:=hin
    split_ifs at equal
    · exact equal ▸ hIn
    · exact equal ▸ hEdge _
  · obtain ⟨_,_,equal⟩:=hout
    exact equal ▸ hEdge _
  · exact prefixFinal_not_lo3 a e g hfin.2 mu p state

private theorem removed_no_lo3 (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Passes.Delay.DepositRepairStock.E) (mu : Mode) (p : Parity)
        (state : DState)
    (r : Fin 4) (e : Direction 3) :
    t e≠some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r) := by
  intro face
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp owned
  change Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i) e=_ at face
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  obtain ⟨rfl,_⟩:=dly_lo_preimage l mu p state 3 j r equal
  exact prefix_not_lo3 a i _ _ hl mu p state rfl

private theorem fresh_ne_lo3 (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j r : Fin 4)
    (mu : Mode) (p : Parity) (state : DState) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f j≠
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r := by
  intro equal
  have h1:=Tile.Construction.Passes.Delay.DepositRepairInternal.freshRendered_first f j
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ r 0 'c'
      (lo3_first mu p state)
  rw [← lo3_frame] at h2
  rw [equal,h2] at h1
  cases h1

private theorem new_lo3_empty (mu : Mode) (p : Parity) (state : DState) (r : Fin 4)
    (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairInternal.newFibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨owned,face⟩:=(Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mp
      member
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      face with
    ⟨_,_,equal⟩ | ⟨n,equal⟩ | ⟨d,l,last,_,equal⟩
  · have contradiction:=(dly_lo_preimage _ mu p state 3 j r equal.symm).1
    cases contradiction
  · exact fresh_ne_lo3 _ j r mu p state equal.symm
  · have typed:=(dly_lo_preimage l mu p state 3 j r equal.symm).1
    exact prefixFinal_not_lo3 a d l last mu p state typed

private theorem lo3_ne_oldFork (mu : Mode) (p : Parity) (state : DState)
    (r j : Fin 4) (oldParity : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j oldParity e≠
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositProbeTailBoundary.oldFork_faces j oldParity e _ face
      with equal | equal | equal
  · exact closed_lo3_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.guide_closed
      oldParity) mu p state r j equal
  · exact side_lo3_apart _ 0 mu p state r j equal
  · exact closed_lo3_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.launch_closed
      oldParity) mu p state r j equal

private theorem U5_lo3_eq (mu : Mode) (p : Parity) (state : DState) (r : Fin 4)
    (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=
    Tile.Construction.Labels.Inventory.r5Inventory.fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r)) := by
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j q _
    exact lo3_ne_oldFork mu p state r j q e
  · intro j q _
    unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
    split_ifs
    · intro face
      exact side_lo3_apart _ (j+2) mu p state r 2
        (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.seamLabel_eq] using
                (Option.some.inj face).symm)
    · exact lo3_ne_oldFork mu p state r j q e

private theorem F_lo3_eq (j r : Fin 4) (mu : Mode) (p : Parity) (state : DState) :
    (Tile.Construction.Family.F0.family j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=
    (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r)) := by
  unfold Tile.Construction.Family.Family.fibre
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  simp only [Finset.filter_union]
  change (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r)) ∪
    (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r))) ∪
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r))) ∪
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r)) ∪
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre zm
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north mu (.lo p state 3)) r))=_
  rw [trv_lo3_empty j r mu p state,lft_lo3_empty j r mu p state zm,
    tdm_lo3_empty j r mu p state,tdn_lo3_empty j r mu p state zm]
  simp
  rfl


attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

private theorem old_lo3_fibre (mu : Mode) (p : Parity) (state : DState) (r : Fin 4)
    (t : PhysicalTile 3 String) :
    t∈Tile.Construction.Labels.Inventory.r5Inventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r)) ↔
    t=Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
        (Tile.Construction.Passes.Delay.Driver.luTile mu p state) := by
  constructor
  · intro member
    obtain ⟨stock,face⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp member
    obtain ⟨k,owned⟩:=(Tile.Construction.Family.Inventory.mem_stock
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp stock
    have familyMember : t∈(Tile.Construction.Labels.Inventory.r5Inventory.family k).fibre zm
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
            (.north mu (.lo p state 3)) r)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨owned,face⟩
    have notDeleted : ¬Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t := by
      intro deleted
      obtain ⟨j,q,_,rfl⟩:=(Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mp deleted
      exact lo3_ne_oldFork mu p state r j q zm face
    have installed:=Tile.Construction.Family.ExemptWorld.mem_installed_family_of_old owned
        notDeleted
    cases k with
    | f j =>
      change t∈(Tile.Construction.Family.F0.family j).fibre _ _ at familyMember
      rw [F_lo3_eq j r mu p state] at familyMember
      obtain ⟨rfl,equal⟩:=(dly_lo_component_fibre mu p state j r t).mp familyMember
      exact equal
    | q6e j =>
      change t∈(Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre _ _ at familyMember
      rw [q6e_lo3_empty j r mu p state zm] at familyMember
      exact False.elim (Finset.notMem_empty t familyMember)
    | z10b j =>
      rw [z10b_lo3_empty j r mu p state zm] at familyMember
      exact False.elim (Finset.notMem_empty t familyMember)
    | _ =>
      have occupied:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨installed,face⟩
      rw [catalog_lo3_empty _ trivial mu p state r zm] at occupied
      exact False.elim (Finset.notMem_empty t occupied)
  · rintro rfl
    have member:=(dly_lo_component_fibre mu p state r r _).mpr ⟨rfl,rfl⟩
    rw [← F_lo3_eq r r mu p state] at member
    obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f
        r,stock⟩,face⟩

/-- The final head's actual receiving zm fibre keeps the complete original
DELAY reader tile, its state, mode and physical frame. Foreign launch
senders on zp are not discarded from the source inventory. -/
theorem star_lo3_fibre (mu : Mode) (p : Parity) (state : DState) (r : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p state 3)) r))=
    {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
        (Tile.Construction.Passes.Delay.Driver.luTile mu p state)} := by
  apply Finset.ext
  intro t
  rw [Finset.mem_singleton]
  constructor
  · intro member
    obtain ⟨stock,face⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory) (t:=t)).mp member
    rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mp stock with
        ⟨old,_⟩ | new
    · have member : t∈Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre zm
          (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
              (.north mu (.lo p state 3)) r)) :=
        Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨old,face⟩
      rw [U5_lo3_eq mu p state r zm] at member
      exact (old_lo3_fibre mu p state r t).mp member
    · have member:=(Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mpr
        ⟨new,face⟩
      rw [new_lo3_empty mu p state r zm] at member
      exact False.elim (Finset.notMem_empty t member)
  · intro equal
    have old:=(old_lo3_fibre mu p state r t).mpr equal
    rw [← U5_lo3_eq mu p state r zm] at old
    obtain ⟨stock,face⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam) (t:=t)).mp old
    have notRemoved : t∉Tile.Construction.Passes.Delay.DepositRepairStock.E := by
      intro owned
      exact removed_no_lo3 t owned mu p state r zm face
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
      ⟨(Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mpr
          (Or.inl ⟨stock,notRemoved⟩),face⟩



private theorem retained_ne_oldFork (g : Label) (hg : RetainedQuery g)
    (r j : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p e≠some
        (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) := by
  intro h
  rcases Tile.Construction.Passes.Delay.DepositProbeTailBoundary.oldFork_faces j p e _ h with
      h | h | h
  · exact closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.guide_closed p) g
      (retained_route g hg) r j h
  · exact side_apart _ 0 g (retained_route g hg) r j h
  · exact closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.launch_closed p) g
      (retained_route g hg) r j h

private theorem U5_retained_eq (g : Label) (hg : RetainedQuery g) (r : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
      Tile.Construction.Labels.Inventory.r5Inventory.fibre e
          (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) := by
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j p _
    exact retained_ne_oldFork g hg r j p e
  · intro j p _
    unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
    split_ifs
    · intro h
      exact side_apart _ (j+2) g (retained_route g hg) r 2
        (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.seamLabel_eq] using
                (Option.some.inj h).symm)
    · exact retained_ne_oldFork g hg r j p e

private theorem F_retained_fibre (j r : Fin 4) (g : Label) (hg : RetainedQuery g)
    (e : Direction 3) :
    (Tile.Construction.Family.F0.family j).fibre e (some
        (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
      (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre e
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) := by
  unfold Tile.Construction.Family.Family.fibre
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  simp only [Finset.filter_union]
  change (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ∪
    (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))) ∪
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))) ∪
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ∪
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=_
  rw [trv_retained_empty j r g hg e,lft_retained_empty j r g hg e,
    tdm_retained_empty j r g hg e,tdn_retained_empty j r g hg e]
  simp
  rfl

private theorem old_retained_fibre (g : Label) (hg : RetainedQuery g)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Labels.Inventory.r5Inventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ↔
    ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp ht
    obtain ⟨k,hk⟩:=(Tile.Construction.Family.Inventory.mem_stock
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp hs
    have member : t∈(Tile.Construction.Labels.Inventory.r5Inventory.family k).fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) :=
            Tile.Construction.Family.Family.mem_fibre.mpr ⟨hk,hf⟩
    have notDeleted : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t := by
      intro hd
      obtain ⟨j,p,_,rfl⟩:=(Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mp hd
      exact retained_ne_oldFork g hg r j p _ hf
    have installed := Tile.Construction.Family.ExemptWorld.mem_installed_family_of_old hk notDeleted
    cases k with
    | f j =>
      change t ∈ (Tile.Construction.Family.F0.family j).fibre _ _ at member
      rw [F_retained_fibre j r g hg] at member
      obtain ⟨rfl,u,hu,he⟩:=(dly_route_fibre g (retained_route g hg) j r e t).mp member
      exact ⟨u,hu,he⟩
    | q6e j =>
      change t ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre _ _ at member
      rw [q6e_old_retained_empty j r g hg] at member
      exact False.elim (Finset.notMem_empty t member)
    | z10b j =>
      rw [z10b_retained_empty j r g hg] at member
      exact False.elim (Finset.notMem_empty t member)
    | _ =>
      have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨installed,hf⟩
      rw [catalog_retained_empty _ trivial g hg r] at hm
      exact False.elim (Finset.notMem_empty t hm)
  · rintro ⟨u,hu,rfl⟩
    have member := (dly_route_fibre g (retained_route g hg) r r e _).mpr ⟨rfl,u,hu,rfl⟩
    rw [← F_retained_fibre r r g hg] at member
    obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f
        r,hs⟩,hf⟩

/-- Exact whole-U* receiver projection for retained route/west ports.
The physical frame, full native tile, and the actual receiving face survive
the catalogue, fork replacement, old-prefix deletion and repaired-N folds. -/
theorem star_retained_fibre (g : Label) (hg : RetainedQuery g)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ↔
    ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory) (t:=t)).mp ht
    rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mp hs with ⟨hs,_⟩ | hn
    · have old : t∈Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
          (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) :=
              Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hs,hf⟩
      rw [U5_retained_eq g hg r] at old
      exact (old_retained_fibre g hg r e t).mp old
    · have hn' := (Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mpr
        ⟨hn,hf⟩
      rw [new_retained_fibre_empty g hg r] at hn'
      exact False.elim (Finset.notMem_empty t hn')
  · intro native
    have old := (old_retained_fibre g hg r e t).mpr native
    rw [← U5_retained_eq g hg r] at old
    obtain ⟨hs,hf⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam) (t:=t)).mp old
    have notE : t∉Tile.Construction.Passes.Delay.DepositRepairStock.E := by
      intro hE
      exact removed_no_retained t hE g hg r _ hf
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨(Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mpr (Or.inl ⟨hs,notE⟩),
        hf⟩

private theorem lower_faces_retained (mu : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x y : Int)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints x y first).length)
    (e : Direction 3) (g : Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile mu p k first
        x y i e=some g) :
    RetainedQuery g := by
  obtain hin | hout | hlast := Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    _ _ _ _ _ i e g hf
  · obtain ⟨_,hg⟩:=hin
    split_ifs at hg <;> subst g <;> trivial
  · obtain ⟨_,_,rfl⟩:=hout
    trivial
  · obtain ⟨_,hg⟩:=hlast
    obtain ⟨_,rfl⟩:=Prod.mk.inj (Option.some.inj hg)
    trivial

/-- Every occupied face of an original lower/west/fork segment is a
retained route or west label. This is a source constructor projection. -/
private theorem segment_faces_retained (mu : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n<78) (e : Direction 3) (g : Label)
    (hf : (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first final n).2 e=some
        g) :
    RetainedQuery g := by
  by_cases hl : n<(Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints 31 0
      first).length
  · rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_lower mu p s first final ⟨n,hl⟩]
      at hf
    exact lower_faces_retained mu p (keyOf s) first 31 0 ⟨n,hl⟩ e g hf
  · have hn47 : 47≤n := by have h:=Tile.Construction.Passes.Delay.SegmentGeometry.lower_length first; omega
    by_cases hw : n<77
    · let i : Fin 30:=⟨n-47,by omega⟩
      have he : n=47+i.val := by dsimp [i]; omega
      rw [he,Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_west mu p s first final i]
          at hf
      change (Tile.Construction.Passes.Delay.West.westTile mu p (keyOf s) i e).map Label.west=some g
          at hf
      obtain ⟨w,_,rfl⟩:=Option.map_eq_some_iff.mp hf
      trivial
    · have hn77 : n=77 := by omega
      subst n
      rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_fork] at hf
      change Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile mu p
          (keyOf s) e=some g at hf
      unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile at hf
      split_ifs at hf <;> simp only [Option.some.injEq] at hf
      all_goals first | (subst g; trivial) | contradiction

private theorem star_singleton_of_native (g : Label) (hg : RetainedQuery g)
    (r : Fin 4) (e : Direction 3) (u : PhysicalTile 3 Label)
    (native : Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g)={u}) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u} := by
  ext t
  rw [star_retained_fibre g hg r e t,native]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨v,rfl,rfl⟩
    rfl
  · intro h
    exact ⟨u,rfl,h.symm⟩

/-- Whole-U* full-child receiver for every original segment ordinal,
including its selected next-segment/head join. -/
theorem segment_edge_receiver_star (mu : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s)=true)
    (first final : Bool) (n : Nat) (hn : n<78) (r : Fin 4) :
    ∃g : Label,
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first final n).2
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n)=some g ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r
          (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n).opposite)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
        {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove mu p s first
              final (n+1)).2} := by
  obtain ⟨g,hf,he⟩:=Tile.Construction.Passes.Delay.SegmentConsumer.source_edge_receiver mu p s hs
      first final n hn
  exact ⟨g,hf,star_singleton_of_native g
    (segment_faces_retained mu p s first final n hn _ g hf) r _ _ he⟩


open Tile.Construction.Passes.Out.OutgoingSource

private abbrev TailDeposit (run : DelayRun) :=
  ∃ph bit first final,run.key=.deposit ph bit first final
private abbrev tailNative (run : DelayRun) :=
  (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode run.parity
      run.key 0 0
    run.word.bits.length).drop
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
        (32*(run.word.bits.length : Int)-1) 0 run.key).length

private theorem tail_source_length (run : DelayRun) (deposit : TailDeposit run)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true) (j : Fin 4) :
    ((SourcePiece.delayTail run deposit continuing).moves j).length=(tailNative run).length := by
  simp only [SourcePiece.moves,List.length_map]

private def tailIndex (run : DelayRun) (deposit : TailDeposit run)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run deposit continuing) : Fin (tailNative run).length :=
  ⟨r.index.val,by
    have h:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
    rw [tail_source_length] at h
    exact lt_of_lt_of_eq r.index.isLt h⟩

private theorem tail_source_move (run : DelayRun) (deposit : TailDeposit run)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run deposit continuing) :
    r.localMove=((tailNative run)[(tailIndex run deposit continuing r source).val].1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (tailNative run)[(tailIndex run deposit continuing r source).val].2) := by
  unfold Occurrence.localMove
  simp only [source,SourcePiece.moves,List.getElem_map]
  rfl

private theorem tail_native_head (run : DelayRun) :
    (tailNative run).head?=some
      (pos (-1+32*(run.word.bits.length : Int)) 8 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key) := by
  unfold tailNative
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing]
  simp only [List.singleton_append,List.cons_append,List.head?_cons,zero_sub,zero_add]

private theorem tail_zero_move (run : DelayRun) (deposit : TailDeposit run)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run deposit continuing) (zero : r.index.val=0) :
    r.localMove=(pos (-1+32*(run.word.bits.length : Int)) 8 5,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key)) := by
  have hzero : 0<(tailNative run).length := by
    have h:=(tailIndex run deposit continuing r source).isLt
    change r.index.val<_ at h
    omega
  have hhead:=tail_native_head run
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hzero] at hhead
  have he:=(Option.some.inj hhead)
  rw [tail_source_move run deposit continuing r source]
  change ((tailNative run)[r.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (tailNative run)[r.index.val].2)=_
  simp only [zero,he]

/-- The first retained fork's assigned input is its actual repaired
producer cell. No induction or input-occupancy premise is needed. -/
private theorem tail_zero_input_back (run : DelayRun) (deposit : TailDeposit run)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run deposit continuing) (zero : r.index.val=0) :
    nbr r.position ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn xp)=
      r.predecessorPosition := by
  have hw : run.word.bits≠[] := by
    have h:=r.nonemptyWord
    rw [source] at h
    exact h
  have hL : 0<run.word.bits.length:=List.length_pos_of_ne_nil hw
  have hcol:=Tile.Construction.Passes.Fup.Links.columnOrigin_eq
    (L:=run.word.bits.length) (c:=run.word.bits.length-1) (by omega)
  have pred : r.predecessorLocal=pos (32*(run.word.bits.length : Int)) 8 5 := by
    unfold Occurrence.predecessorLocal
    rw [dif_pos zero,source]
    simp only [SourcePiece.producer,hcol]
    funext d
    fin_cases d <;> simp [Position.translate_apply,pos] <;> omega
  have current : r.localMove.1=pos (-1+32*(run.word.bits.length : Int)) 8 5 :=
    congrArg Prod.fst (tail_zero_move run deposit continuing r source zero)
  change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
      xp)=
    r.frame.place r.predecessorLocal
  rw [current,pred,Tile.Construction.Return.KeyedReturnContact.place_nbr]
  congr 1
  funext d
  fin_cases d <;> simp [nbr,Position.translate_apply,Direction.step,xp,pos,
    AxisSign.coefficient,Pi.single_apply] <;> ring

open Tile.Simulation Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingPassWriters
open Tile.Construction.Passes.Out.OutgoingStationChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Every current DELAY station ordinal is a genuine earlier writer
before any retained-tail ordinal, through its actual repaired deposit join. -/
private theorem tail_station_writer (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (deposit : TailDeposit run)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run deposit continuing)
    (column : Fin run.word.bits.length)
    (index : Fin ((SourcePiece.delayStation run column).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b<history.rank a) (w : Occurrence),
      (T.1 b (lt_trans hb ha)).source=.outgoing w ∧
      w.source=.delayStation run column ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  have hnot : NotOutStation r.source := by rw [source]; trivial
  obtain ⟨a0,ha0,r0,h0,s0,f0,i0⟩:=
    piece_index_writer T _ a ha rfl r registered hnot 0 (Nat.zero_le _)
  obtain ⟨a1,ha1,b,h1,join,f1,_⟩:=
    join_writer T a0 (lt_of_le_of_lt ha0 ha) r0 h0 (s0 ▸ hnot) i0
      (fun h=>by simp only [IsEntry,s0,source] at h)
  rw [s0,source] at join
  have hb : ∃dep,b.source=.delayNew run dep := by
    generalize hbs : b.source=bs at join
    cases join with
    | delayRejoin _ dep _ => exact ⟨dep,rfl⟩
  obtain ⟨dep,hbs⟩:=hb
  have frame : b.frame=r.frame:=f1.trans f0
  let index' : Fin ((SourcePiece.delayStation run column).moves b.frame.turn).length :=
    ⟨index.val,by rw [frame]; exact index.isLt⟩
  obtain ⟨a2,ha2,w,hw,ws,wf,wi⟩:=route_station_writer T
    (Tile.Construction.Passes.Delay.StripWriters.delayFamily (code:=code) (hcode:=hcode)
        (hseed:=hseed) run)
    a1 (lt_trans ha1 (lt_of_le_of_lt ha0 ha)) b h1 (by rw [hbs]; trivial)
    (fun r' hr' h=>by simp only [IsEntry,hr',hbs] at h)
    (fun b' h=>by
      rw [hbs] at h
      cases h with
      | delayNew _ c column _ => exact ⟨c,column,rfl⟩)
    column index'
  exact ⟨a2,lt_trans ha2 (lt_of_lt_of_le ha1 ha0),w,hw,ws,wf.trans frame,wi⟩

/-- The inherited actual strip supplies the last middle-fork stop. -/
private theorem outgoing_stop_mem_Blk (r : Occurrence) :
    r.frame.place (pos (-1) 8 4) ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have hs : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
      some (.outgoing r.source.context r.frame) := rfl
  rw [hs]
  change _ ∈ (needs hcode hseed (.outgoing r.source.context r.frame)).map Need.position
  unfold needs
  exact List.mem_map.mpr ⟨⟨.stop,r.frame.place (pos (-1) 8 4)⟩,
    by simp [strip],rfl⟩

private theorem station_guide_position (run : DelayRun) (column : Fin run.word.bits.length)
    (j : Fin 4) :
    ∃i : Fin ((SourcePiece.delayStation run column).moves j).length,
      (((SourcePiece.delayStation run column).moves j).get i).1=
        Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6) := by
  let i : Fin 63:=⟨40,by decide⟩
  have point : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i=(31,8,6) := by decide
  let s:=Engine.stateAt (.delay run.initial) run.word.bits column.val
  let bit:=run.word.bits[column.val]
  let tile:=Tile.Construction.Passes.Delay.Guide.guideTile run.mode run.parity (delta s bit).2 i
  have native : (pos 31 8 6,tile)∈Tile.Construction.Passes.Delay.Station.stationPiece run.mode
      run.parity s bit := by
    apply List.mem_append_left
    apply List.mem_append_right
    unfold Tile.Construction.Passes.Delay.Guide.guidePiece
    refine List.mem_map.mpr ⟨i,List.mem_finRange i,?_⟩
    rw [point]
  have member : (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6),
      delayTile j tile)∈(SourcePiece.delayStation run column).moves j := by
    exact List.mem_map.mpr ⟨(pos 31 8 6,tile),native,rfl⟩
  obtain ⟨index,he⟩:=List.mem_iff_get.mp member
  exact ⟨index,congrArg Prod.fst he⟩

/-- The guide cap at every original column is occupied strictly before
the actual tail node, so it cannot be the next birth's cell. -/
private theorem tail_guide_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (deposit : TailDeposit run)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run deposit continuing)
    (column : Fin run.word.bits.length)
    (position : r.frame.place
      (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6))=
        (history.placement c).position) : False := by
  obtain ⟨index,hi⟩:=station_guide_position run column r.frame.turn
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩:=tail_station_writer T a ha r registered run deposit continuing source
      column index
  have wp:=writer_position w (.delayStation run column) r.frame index ws wf wi
  rw [hi] at wp
  have node:=(T.1 b (lt_trans hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position:=(congrArg Prod.fst node).symm
  exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
      (earlier.trans (wp.trans position))

private theorem tail_drop_one_head (run : DelayRun)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (nonempty : 0<run.word.bits.length) :
    ((tailNative run).drop 1).head?=some
      (translateMove (pos (-1+32*(run.word.bits.length : Int)-31) 0 0)
        (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove run.mode run.parity
            run.finalState)) := by
  have first := (Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain
    (Tile.Construction.Passes.Delay.StationParents.delayFrameMap run.frame (pos 0 0 0))
    run.mode run.parity run.finalState continuing run.word.bits.length
    run.word.bits.length le_rfl).2
  have nz : run.word.bits.length≠0:=by omega
  have same : decide (run.word.bits.length=run.word.bits.length)=true:=by simp
  rw [if_neg nz,same] at first
  rw [← Tile.Construction.Passes.Delay.ReturnParents.prefix_lower_full run.mode run.parity
      run.finalState
    run.word.bits.length nonempty] at first
  unfold tailNative
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing]
  simp only [List.singleton_append,List.cons_append,List.drop_succ_cons,List.drop_zero]
  exact first

private theorem tail_first_two (run : DelayRun)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (nonempty : 0<run.word.bits.length) :
    ∃rest,tailNative run=
      (pos (-1+32*(run.word.bits.length : Int)) 8 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key)::
      translateMove (pos (-1+32*(run.word.bits.length : Int)-31) 0 0)
        (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove run.mode run.parity
            run.finalState)::rest := by
  obtain ⟨rest0,head⟩:=List.head?_eq_some_iff.mp (tail_native_head run)
  obtain ⟨rest,second⟩:=List.head?_eq_some_iff.mp (tail_drop_one_head run continuing nonempty)
  rw [head] at second
  simp only [List.drop_succ_cons,List.drop_zero] at second
  exact ⟨rest,by rw [head,second]⟩


private theorem tail_choice_none (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont) : r.choice=none := by
  have h:=r.choice_eq
  have hf : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=k
    rw [source]; rfl
  rw [hf] at h
  cases hc : r.choice with
  | none => rfl
  | some v => rw [hc] at h; cases h

/-- The successor retains the original piece, frame, word and source ordinal. -/
private theorem tail_serial_target (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont) (ref : EntryRef)
    (more : r.index.val+1<(tailNative run).length) :
    ∃after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧
      after.predecessorLocal=r.localMove.1 ∧ after.index.val=r.index.val+1 ∧
          after.source=r.source := by
  have bound : r.index.val+1<(r.source.moves r.frame.turn).length := by
    have length:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
    rw [tail_source_length] at length
    exact lt_of_lt_of_eq more length.symm
  let after : Occurrence:=⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,bound⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  · unfold ChoiceStep
    rw [tail_choice_none run dep cont r source]
    exact Or.inl rfl
  · change (if h : r.index.val+1=0 then _ else _)=_
    rw [dif_neg (by omega)]
    rfl

private theorem tail_frame_injective (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

private theorem tail_input_of_neighbor (r : Occurrence) (e : Direction 3)
    (h : nbr r.position e=r.predecessorPosition) : r.inputFace=e := by
  let d:=(Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e
  have hd : r.frame.direction d=e := by
    change (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn)
        ((Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e)=e
    exact Equiv.apply_symm_apply _ _
  have localEdge : nbr r.localMove.1 d=r.predecessorLocal := by
    apply tail_frame_injective r.frame
    rw [← Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change nbr (r.frame.place r.localMove.1) (r.frame.direction d)=r.frame.place r.predecessorLocal
    rw [hd]
    exact h
  change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=e
  rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ localEdge]
  exact hd

/-- At the retained fork, neither the actual repaired predecessor nor
its completed guide cap can be the new birth. Only the selected lower
reset port remains. The blockers are produced from the original Tower. -/
private theorem tail_zero_direction (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont) (zero : r.index.val=0) :
    (raw.parent c).direction.opposite=(Tile.Construction.Family.FrameAction.standard String).rotDir
        r.frame.turn zm := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have move:=tail_zero_move run dep cont r source zero
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd] at face
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  have possible : d=xp ∨ d=zm ∨ d=zp := by
    change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode
        run.parity run.key d).map _=some label at face
    by_contra h
    have hp : d≠xp:=fun hp=>h (Or.inl hp)
    have hm : d≠zm:=fun hm=>h (Or.inr (Or.inl hm))
    have hz : d≠zp:=fun hz=>h (Or.inr (Or.inr hz))
    simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile,hp,hm,hz,
        ite_false,Option.map_none] at face
    cases face
  rcases possible with hp | hm | hz
  · have back:=tail_zero_input_back run dep cont r source zero
    rw [← hp,← he] at back
    apply False.elim
    apply fresh
    rw [position,back]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.outgoing r : AuthSource code hcode hseed)
  · exact he.trans (congrArg ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn) hm)
  · have hw : run.word.bits≠[] := by
      have h:=r.nonemptyWord
      rw [source] at h
      exact h
    have nonempty:=List.length_pos_of_ne_nil hw
    let column : Fin run.word.bits.length:=⟨run.word.bits.length-1,by omega⟩
    have col:=Tile.Construction.Passes.Fup.Links.columnOrigin_eq (L:=run.word.bits.length)
      (c:=column.val) column.isLt
    have cap : nbr r.position e=r.frame.place
        (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6)) := by
      rw [he,hz,Occurrence.position,move]
      change nbr (r.frame.place (pos (-1+32*(run.word.bits.length : Int)) 8 5))
        (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn zp)=_
      rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
      congr 1
      rw [col]
      funext axis
      fin_cases axis <;> simp [nbr,Position.translate_apply,Direction.step,zp,pos,
        AxisSign.coefficient,Pi.single_apply,column] <;> omega
    exact False.elim (tail_guide_not_birth T c hc a (hc ▸ ha) r registered run dep cont source
      column (cap.symm.trans position.symm))

/-- The first retained fork has its actual indexed full lower child;
no full-tile equality or input readiness is supplied by the caller. -/
private theorem raw_tail_zero_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont) (zero : r.index.val=0) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have direction:=tail_zero_direction T c hc a ha parent r registered run dep cont source zero
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn zm
      at direction
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have hw : run.word.bits≠[] := by
    have h:=r.nonemptyWord
    rw [source] at h
    exact h
  obtain ⟨rest,list⟩:=tail_first_two run cont (List.length_pos_of_ne_nil hw)
  have more : r.index.val+1<(tailNative run).length := by rw [zero,list]; simp
  obtain ⟨after,graph,href,hpar,none,frame,pred,index,sameSource⟩:=
    tail_serial_target run dep cont r source (.birth (history.rank c)) more
  have afterSource : after.source=.delayTail run dep cont := sameSource.trans source
  have nextMove:=tail_source_move run dep cont after afterSource
  have one : after.index.val=1:=by omega
  change after.localMove=((tailNative run)[after.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile after.frame.turn
        (tailNative run)[after.index.val].2) at nextMove
  have lookup : (tailNative run)[after.index.val]?=some
      (translateMove (pos (-1+32*(run.word.bits.length : Int)-31) 0 0)
        (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove run.mode run.parity
            run.finalState)) := by
    rw [one,list]
    rfl
  have bound : after.index.val<(tailNative run).length :=
    (tailIndex run dep cont after afterSource).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  rw [value,frame] at nextMove
  have move:=tail_zero_move run dep cont r source zero
  have native:=Tile.Construction.Passes.Delay.SegmentStarts.delayFamily_lowerStart_fibre
    run.mode run.parity run.finalState cont true
  have receiver:=star_singleton_of_native (.route run.mode run.parity run.key (.lowerStart true))
    (by trivial) r.frame.turn zp _ native
  have labelEq : label=Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.route run.mode run.parity run.key (.lowerStart true)) r.frame.turn := by
    change r.localMove.2 e=some label at face
    rw [move] at face
    simp only [Prod.snd] at face
    rw [direction,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply] at face
    exact Option.some.inj
        (by simpa [Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile,zm,xp]
                using face.symm)
  have child : (history.placement c).tile=after.tile := by
    have hm:=Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
    rw [labelEq,direction,← Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
        at hm
    change _∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn zp) _ at hm
    rw [receiver] at hm
    have tile:=Finset.mem_singleton.mp hm
    change _=after.localMove.2
    rw [nextMove]
    exact tile
  have edge : nbr r.position e=after.position := by
    rw [direction,Occurrence.position,move,Occurrence.position,nextMove,frame]
    change nbr (r.frame.place (pos (-1+32*(run.word.bits.length : Int)) 8 5))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn zm)=_
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> simp
                        [translateMove,
        Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove_position,
      Position.translate_apply,nbr,Direction.step,zm,pos,AxisSign.coefficient,
          Pi.single_apply] <;> ring
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [frame,pred]
  have incoming : after.inputFace=e.opposite:=tail_input_of_neighbor after e.opposite
    (by rw [predecessor,← edge]; exact nbr_nbr_opposite _ _)
  refine ⟨after,⟨graph,hpar,predecessor.symm,?_,?_⟩,href,hpar,none,
    Prod.ext (position.trans edge) child⟩
  · rw [incoming,← edge]; exact nbr_nbr_opposite _ _
  · refine ⟨label,?_,?_⟩
    · rw [incoming,← child]; exact recv
    · rw [incoming,Direction.opposite_opposite]; exact face

/-- Original reversed source segments, with the original first flag. -/
private abbrev tailSegments (run : DelayRun) (m : Nat) :=
  (List.range m).reverse.flatMap fun i =>
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key
      (decide (i+1=run.word.bits.length)) (-1+32*((i+1 : Nat) : Int)) 0

private abbrev tailHead (run : DelayRun) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece run.mode run.parity run.key
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
        run.key) (-1) 0

private theorem tail_source_decomposition (run : DelayRun) :
    tailNative run=
      [(pos (-1+32*(run.word.bits.length : Int)) 8 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key)] ++
      tailSegments run run.word.bits.length ++ tailHead run := by
  unfold tailNative
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing]
  rfl

private theorem tailSegments_succ (run : DelayRun) (m : Nat) :
    tailSegments run (m+1)=
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
          run.key
        (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0 ++
      tailSegments run m := by
  simp only [tailSegments,List.range_succ,List.reverse_append,List.reverse_singleton,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem tail_segment_length (run : DelayRun) (first : Bool) (x : Int) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key first x 0).length=78 := by
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift,List.length_map]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece,
      List.length_append,
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerPiece,List.length_map,
        List.length_finRange,
    Tile.Construction.Passes.Delay.SegmentGeometry.lower_length,
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.westPiece,List.length_singleton]

private theorem take_length_add_append {α : Type} (pre post : List α) (n : Nat) :
    (pre++post).take (pre.length+n)=pre++post.take n := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.take_succ_cons] using
      congrArg (List.cons x) ih

/-- Actual prefix membership is authenticated by the retained source list,
with no independently supplied occupancy invariant. -/
private theorem tail_native_prior (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont) (q : Position 3)
    (member : q∈((tailNative run).take r.index.val).map Prod.fst) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply Tile.Construction.Passes.Out.ReturnRegistration.prior_mem_Blk
  obtain ⟨m,hm,rfl⟩:=List.mem_map.mp member
  have moves : r.source.moves r.frame.turn=(tailNative run).map fun m=>
      (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2) := by
    have h:=congrArg (fun P : SourcePiece=>P.moves r.frame.turn) source
    exact h
  generalize r.index.val=k at hm ⊢
  rw [moves]
  change _∈(((tailNative run).map fun m=>
    (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2)).take
        k).map _
  rw [← List.map_take,List.map_map]
  exact List.mem_map.mpr ⟨m,hm,rfl⟩

/-- An exact segment cut produces both kinds of earlier source cells used
by the native segment certificate: the completed prefix and earlier
ordinals of this same original segment. -/
private theorem tail_segment_prefix (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont)
    (pre segment post : List (PhysicalMove 3 Label)) (n : Nat)
    (cut : tailNative run=pre++segment++post)
    (index : r.index.val=pre.length+n) (bound : n ≤ segment.length)
    (q : Position 3) (member : q∈(pre++segment.take n).map Prod.fst) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply tail_native_prior run dep cont r source q
  rw [cut,index,List.append_assoc,take_length_add_append,
    List.take_append_of_le_length bound]
  exact member

private abbrev tailSegment (run : DelayRun) (m : Nat) :=
  Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
      run.key
    (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0

/-- A source cut is an exact equality of the emitted full move list.
The prefix's last point is the already produced fork, not a new input
occupancy assumption. -/
private abbrev TailSourceCut (run : DelayRun) (xs : List (PhysicalMove 3 Label)) (n : Nat) : Prop :=
  (∃m pre i, m<run.word.bits.length ∧ i<78 ∧
    xs=pre++tailSegment run m++tailSegments run m++tailHead run ∧
    n=pre.length+i ∧
    pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) ∨
  (∃pre i, i<(tailHead run).length ∧ xs=pre++tailHead run ∧
    n=pre.length+i ∧ pre.getLast?.map Prod.fst=some (pos (-1) 8 5))

private theorem tail_suffix_cut (run : DelayRun) (m : Nat) (hm : m≤run.word.bits.length)
    (pre : List (PhysicalMove 3 Label))
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*(m : Int)) 8 5))
    (n : Nat) (lower : pre.length≤n)
    (upper : n<(pre++tailSegments run m++tailHead run).length) :
    TailSourceCut run (pre++tailSegments run m++tailHead run) n := by
  induction m generalizing pre with
  | zero =>
    right
    refine ⟨pre,n-pre.length,?_,?_,by omega,?_⟩
    · simp only [tailSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,
        List.append_nil,List.length_append] at upper
      omega
    · simp only [tailSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,List.append_nil]
    · simpa only [Nat.cast_zero,mul_zero,add_zero] using previous
  | succ m ih =>
    have length : (tailSegment run m).length=78:=tail_segment_length run _ _
    have split : pre++tailSegments run (m+1)++tailHead run=
        (pre++tailSegment run m)++tailSegments run m++tailHead run := by
      rw [tailSegments_succ]
      simp only [List.append_assoc]
    by_cases inside : n<pre.length+78
    · left
      refine ⟨m,pre,n-pre.length,by omega,by omega,?_,by omega,previous⟩
      rw [tailSegments_succ]
      simp only [tailSegment,List.append_assoc]
    · have last := Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_last run.mode
        run.parity run.key
        (decide (m+1=run.word.bits.length)) (m+1)
      have lastPoint : (tailSegment run m).getLast?.map Prod.fst=
          some (pos (-1+32*(m : Int)) 8 5) := by
        change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode
            run.parity run.key
          (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0).getLast?.map Prod.fst=_
        change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode
            run.parity run.key
          (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0).getLast?=
          some (pos ((-1+32*((m+1 : Nat) : Int))-32) 8 5,
            Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile run.mode
                run.parity run.key) at last
        rw [last]
        simp only [Option.map_some,Prod.fst]
        congr 1
        funext axis
        fin_cases axis <;> simp [pos] <;> ring
      have previous' : (pre++tailSegment run m).getLast?.map Prod.fst=
          some (pos (-1+32*(m : Int)) 8 5) := by
        rw [List.getLast?_append]
        cases hlast : (tailSegment run m).getLast? with
        | none => rw [hlast] at lastPoint; cases lastPoint
        | some x => simpa only [hlast,Option.some_or,Option.map_some] using lastPoint
      have cut:=ih (by omega) (pre++tailSegment run m) previous'
          (by simp only [List.length_append,length]; omega)
        (by rwa [← split])
      rwa [← split] at cut

/-- Every nonzero actual retained ordinal is in one original segment or
in the emitted head. Width and generation remain symbolic. -/
private theorem tail_source_cut (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont) (nonzero : r.index.val≠0) :
    TailSourceCut run (tailNative run) r.index.val := by
  let pre : List (PhysicalMove 3 Label):=
    [(pos (-1+32*(run.word.bits.length : Int)) 8 5,
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
          run.key)]
  have upper := (tailIndex run dep cont r source).isLt
  change r.index.val<(tailNative run).length at upper
  have split : tailNative run=pre++tailSegments run run.word.bits.length++tailHead run:=
    tail_source_decomposition run
  have cut:=tail_suffix_cut run run.word.bits.length le_rfl pre (by rfl) r.index.val
    (by change 1≤r.index.val; omega) (by rwa [← split])
  rwa [← split] at cut


private theorem segment_source_lookup (run : DelayRun) (first final : Bool)
    (n : Nat) (hn : n<78) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key first 31 0)[n]?=
      some (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
          run.finalState first final n) := by
  have length:=tail_segment_length run first 31
  unfold Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove
      Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves
  change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode
      run.parity run.key first 31 0)[n]?=
    some (((Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity run.key first 31 0 ++
      [Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove run.mode run.parity
          run.finalState final])[n]?).getD _)
  rw [List.getElem?_append_left (by omega)]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

private theorem tail_segment_shift (run : DelayRun) (m : Nat) :
    tailSegment run m=
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
          run.key
        (decide (m+1=run.word.bits.length)) 31 0).map (translateMove (pos (32*(m : Int)) 0 0)) := by
  rw [tailSegment,Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift]
  congr 2
  funext axis
  fin_cases axis <;> simp [pos] <;> ring

private theorem tail_after_segment_head (run : DelayRun)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (m : Nat)
    (bound : m<run.word.bits.length) :
    (tailSegments run m++tailHead run).head?=some
      (translateMove (pos (32*(m : Int)) 0 0)
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove run.mode run.parity
            run.finalState (decide (m=0)))) := by
  have h:=(Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain
    (Tile.Construction.Passes.Delay.StationParents.delayFrameMap run.frame (pos 0 0 0)) run.mode
        run.parity
    run.finalState cont run.word.bits.length m (by omega)).2
  change (tailSegments run m++tailHead run).head?=_ at h
  cases m with
  | zero =>
    simp only [ite_true] at h
    rw [h]
    congr 1
    exact (Tile.Construction.Passes.Delay.ReturnParents.final_exit_full run.mode run.parity
        run.finalState).symm
  | succ m =>
    have neq : decide (m+1=run.word.bits.length)=false:=by simp; omega
    simp only [Nat.add_eq_zero,Nat.one_ne_zero,and_false,ite_false,neq] at h
    rw [h]
    congr 1
    have he:=Tile.Construction.Passes.Delay.ReturnParents.nonfinal_exit_full run.mode run.parity
        run.finalState
      (m+2) (by omega)
    rw [show m+2-1=m+1 by omega] at he
    have nozero : decide (m+1=0)=false:=by simp
    rw [nozero,← he]
    change translateMove (pos ((-1+32*((m+2 : Nat) : Int))-31) 0 0) _=
      translateMove (pos (32*((m+1 : Nat) : Int)) 0 0) _
    congr 2
    push_cast
    ring

/-- The prospective native exit is matched to the actual first full move
of the remaining original source, including the final head join. -/
private theorem tail_segment_extended (run : DelayRun)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (m : Nat)
    (bound : m<run.word.bits.length) :
    ∃rest,tailSegment run m++tailSegments run m++tailHead run=
      ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode run.parity run.finalState
        (decide (m+1=run.word.bits.length)) (decide (m=0))).map
        (translateMove (pos (32*(m : Int)) 0 0)))++rest := by
  obtain ⟨rest,post⟩:=List.head?_eq_some_iff.mp (tail_after_segment_head run cont m bound)
  refine ⟨rest,?_⟩
  rw [List.append_assoc,post,tail_segment_shift]
  simp only [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves,List.map_append,
      List.map_singleton,
    List.singleton_append,List.append_assoc]
  rfl

private theorem tail_segment_native_move (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont) (m : Nat) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : tailNative run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n) :
    r.localMove=
      (Position.translate (pos (32*(m : Int)) 0 0)
        (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          (decide (m+1=run.word.bits.length)) (decide (m=0)) n).1,
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
              run.finalState
            (decide (m+1=run.word.bits.length)) (decide (m=0)) n).2) := by
  have length:=tail_segment_length run (decide (m+1=run.word.bits.length))
    (-1+32*((m+1 : Nat) : Int))
  have lookup : (tailNative run)[r.index.val]?=some
      (translateMove (pos (32*(m : Int)) 0 0)
        (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          (decide (m+1=run.word.bits.length)) (decide (m=0)) n)) := by
    rw [cut,index]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by change n<(tailSegment run m).length; exact hn.trans_le
                                        length.ge),
      tail_segment_shift,List.getElem?_map,segment_source_lookup run _ _ n hn]
    rfl
  have bound : r.index.val<(tailNative run).length:=(tailIndex run dep cont r source).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  rw [tail_source_move run dep cont r source]
  change ((tailNative run)[r.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (tailNative run)[r.index.val].2)=_
  rw [value]
  rfl


private theorem segment_range_prefix (run : DelayRun) (first final : Bool)
    (n : Nat) (hn : n≤78) (q : Position 3)
    (member : q∈(Finset.range n).image
      (fun j=>(Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
          run.finalState first final j).1)) :
    q∈((Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key first 31 0).take n).map Prod.fst := by
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp member
  have bound : j<n:=Finset.mem_range.mp hj
  have length:=tail_segment_length run first 31
  let move:=Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
      run.finalState first final j
  refine List.mem_map.mpr ⟨move,?_,he⟩
  apply List.mem_take_iff_getElem.mpr
  refine ⟨j,by simp only [length]; omega,?_⟩
  exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans
    (segment_source_lookup run first final j (by omega)))

private theorem tail_segment_occupied_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont)
    (m : Nat) (hm : m<run.word.bits.length) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : tailNative run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5))
    (fresh : (history.placement c).position∉(AuthSource.outgoing r :
        AuthSource code hcode hseed).Blk)
    (q : Position 3)
    (occupied : q∈Tile.Construction.Passes.Delay.SegmentConsumer.segmentOccupied run.mode run.parity
        run.finalState
      (decide (m+1=run.word.bits.length)) (decide (m=0)) n)
    (position : r.frame.place (Position.translate (pos (32*(m : Int)) 0 0) q)=
      (history.placement c).position) : False := by
  change q∈Tile.Construction.Passes.Delay.SegmentIndexed.segmentInitial (decide (m=0)) ∪
    (Finset.range n).image (fun j=>(Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove
        run.mode run.parity
      run.finalState (decide (m+1=run.word.bits.length)) (decide (m=0)) j).1) at occupied
  rcases Finset.mem_union.mp occupied with initial | earlier
  · simp only [Tile.Construction.Passes.Delay.SegmentIndexed.segmentInitial,Finset.mem_insert,
      Finset.mem_singleton] at initial
    rcases initial with producer | guard
    · have mem : q=pos 31 8 5:=producer
      have pq : Position.translate (pos (32*(m : Int)) 0 0) q=
          pos (-1+32*((m+1 : Nat) : Int)) 8 5 := by
        rw [mem]
        funext axis
        fin_cases axis <;> simp [Position.translate_apply,pos] <;> ring
      have preMember : Position.translate (pos (32*(m : Int)) 0 0) q∈pre.map Prod.fst := by
        cases last : pre.getLast? with
        | none => rw [last] at previous; cases previous
        | some v =>
          rw [last] at previous
          have vp : v.1=pos (-1+32*((m+1 : Nat) : Int)) 8 5:=Option.some.inj previous
          exact List.mem_map.mpr ⟨v,List.mem_of_getLast? last,vp.trans pq.symm⟩
      have blocked:=tail_segment_prefix (code:=code) (hcode:=hcode) (hseed:=hseed) run dep cont r
          source pre (tailSegment run m)
        (tailSegments run m++tailHead run) n (by simpa only [List.append_assoc] using cut)
        index (by have len : (tailSegment run m).length=78:=tail_segment_length run
                    (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)); rw
                    [len]; omega)
        _ (List.mem_map.mpr (by
          obtain ⟨v,hv,hpos⟩:=List.mem_map.mp preMember
          exact ⟨v,List.mem_append_left _ hv,hpos⟩))
      exact fresh (position ▸ blocked)
    · by_cases zero : m=0
      · have qzero : q=pos (-1) 8 4:=by simpa only [zero,decide_true,ite_true] using guard
        have blocked:=outgoing_stop_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) r
        have same : Position.translate (pos (32*(m : Int)) 0 0) q=pos (-1) 8 4 := by
          rw [qzero,zero]
          funext axis
          fin_cases axis <;> simp [Position.translate_apply,pos]
        rw [same] at position
        exact fresh (position ▸ blocked)
      · have qguide : q=pos (-1) 8 6:=by simpa only [zero,decide_false,Bool.false_eq_true,ite_false]
          using guard
        let column : Fin run.word.bits.length:=⟨m-1,by omega⟩
        have col:=Tile.Construction.Passes.Fup.Links.columnOrigin_eq (L:=run.word.bits.length)
            (c:=column.val) column.isLt
        have same : Position.translate (pos (32*(m : Int)) 0 0) q=
            Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6) := by
          rw [qguide,col]
          funext axis
          have mc : (m : Int)=(column.val : Int)+1:=by dsimp [column]; omega
          fin_cases axis <;> simp [Position.translate_apply,pos] <;> omega
        rw [same] at position
        exact tail_guide_not_birth T c hc a ha r registered run dep cont source column position
  · have native:=segment_range_prefix run (decide (m+1=run.word.bits.length)) (decide (m=0)) n
      (by omega) q earlier
    have member : Position.translate (pos (32*(m : Int)) 0 0) q∈
        ((tailSegment run m).take n).map Prod.fst := by
      rw [tail_segment_shift,← List.map_take,List.map_map]
      obtain ⟨v,hv,hpos⟩:=List.mem_map.mp native
      exact List.mem_map.mpr ⟨v,hv,by rw [← hpos]; rfl⟩
    have blocked:=tail_segment_prefix (code:=code) (hcode:=hcode) (hseed:=hseed) run dep cont r
        source pre (tailSegment run m)
      (tailSegments run m++tailHead run) n (by simpa only [List.append_assoc] using cut)
      index (by have len : (tailSegment run m).length=78:=tail_segment_length run
                  (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)); rw [len]; omega)
      _ (by
        obtain ⟨v,hv,hpos⟩:=List.mem_map.mp member
        exact List.mem_map.mpr ⟨v,List.mem_append_right _ hv,hpos⟩)
    exact fresh (position ▸ blocked)


private theorem tail_target_at (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont) (ref : EntryRef)
    (next : PhysicalMove 3 Label) (lookup : (tailNative run)[r.index.val+1]?=some next) :
    ∃after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorLocal=r.localMove.1 ∧
      after.localMove=(next.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
          r.frame.turn next.2) := by
  have more : r.index.val+1<(tailNative run).length:=(List.getElem?_eq_some_iff.mp lookup).1
  obtain ⟨after,graph,href,hpar,none,frame,pred,index,same⟩:=
    tail_serial_target run dep cont r source ref more
  refine ⟨after,graph,href,hpar,none,frame,pred,?_⟩
  have afterSource : after.source=.delayTail run dep cont:=same.trans source
  have move:=tail_source_move run dep cont after afterSource
  have lookup' : (tailNative run)[after.index.val]?=some next:=by rwa [index]
  have bound : after.index.val<(tailNative run).length:=(tailIndex run dep cont after
      afterSource).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup')
  change after.localMove=((tailNative run)[after.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile after.frame.turn
        (tailNative run)[after.index.val].2) at move
  rw [value,frame] at move
  exact move

private theorem raw_tail_serial_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont)
    (out : Direction 3) (next : PhysicalMove 3 Label)
    (direction : (raw.parent c).direction.opposite=out)
    (lookup : (tailNative run)[r.index.val+1]?=some next)
    (edge : nbr r.position out=r.frame.place next.1)
    (receiver : ∃g, r.tile out=some g ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre out.opposite (some g)=
        {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn next.2}) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
    (history.placement c).tile (raw.parent c).direction.opposite at positive
  rw [direction] at position positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  obtain ⟨g,output,singleton⟩:=receiver
  have labelEq : label=g:=Option.some.inj (face.symm.trans output)
  obtain ⟨after,graph,href,hpar,none,frame,pred,move⟩:=tail_target_at run dep cont r source
    (.birth (history.rank c)) next lookup
  have child : (history.placement c).tile=after.tile := by
    have hm:=Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
    rw [labelEq,singleton] at hm
    change _=after.localMove.2
    rw [move]
    exact Finset.mem_singleton.mp hm
  have afterEdge : nbr r.position out=after.position := by
    change nbr r.position out=after.frame.place after.localMove.1
    rw [move,frame]
    exact edge
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [frame,pred]
  have incoming : after.inputFace=out.opposite:=tail_input_of_neighbor after out.opposite
    (by rw [predecessor,← afterEdge]; exact nbr_nbr_opposite _ _)
  refine ⟨after,⟨graph,hpar,predecessor.symm,?_,?_⟩,href,hpar,none,
    Prod.ext (position.trans afterEdge) child⟩
  · rw [incoming,← afterEdge]; exact nbr_nbr_opposite _ _
  · refine ⟨g,?_,?_⟩
    · rw [incoming,← child,← labelEq]; exact recv
    · rw [incoming,Direction.opposite_opposite]; exact output

/-- The two segment flags of tail column `m`: last column of the word, first column. -/
private abbrev tailFirst (run : DelayRun) (m : Nat) : Bool := decide (m+1=run.word.bits.length)
private abbrev tailFinal (m : Nat) : Bool := decide (m=0)

private theorem tail_segment_direction (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont)
    (m : Nat) (hm : m<run.word.bits.length) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : tailNative run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) :
    (raw.parent c).direction.opposite=(Tile.Construction.Family.FrameAction.standard String).rotDir
        r.frame.turn
      (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput
          (decide (m+1=run.word.bits.length)) (decide (m=0)) n) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have move:=tail_segment_native_move run dep cont r source m pre n hn cut index
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  change ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
      run.finalState
    (tailFirst run m) (tailFinal m) n).2 d).map _=some label at face
  by_cases selected : d=Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput
      (tailFirst run m) (tailFinal m) n
  · exact he.trans (congrArg ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn) selected)
  · obtain blocked | empty:=Tile.Construction.Passes.Delay.SegmentConsumer.source_other_blocked
                      run.mode run.parity
      run.finalState _ _ n hn d selected
    · have world : r.frame.place (Position.translate (pos (32*(m : Int)) 0 0)
          (nbr (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
              run.finalState
            (tailFirst run m) (tailFinal m) n).1 d))=
          (history.placement c).position := by
        rw [← route_nbr_translate,← Tile.Construction.Return.KeyedReturnContact.place_nbr]
        change nbr (r.frame.place (Position.translate (pos (32*(m : Int)) 0 0)
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
              run.finalState
            (tailFirst run m) (tailFinal m) n).1))
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d)=_
        rw [← he]
        rw [position,Occurrence.position,move]
      exact False.elim (tail_segment_occupied_not_birth T c hc a (hc ▸ ha) r registered
        run dep cont source m hm pre n hn cut index previous fresh _ blocked world)
    · rw [empty] at face
      cases face

/-- Every original segment ordinal, including both source splices, has
its exact original full child. The source cut will be supplied by the
symbolic reversed-list classification, not by a public caller. -/
private theorem raw_tail_segment_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont)
    (m : Nat) (hm : m<run.word.bits.length) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : tailNative run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  let first:=decide (m+1=run.word.bits.length)
  let final:=decide (m=0)
  let out:=Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n
  let next:=translateMove (pos (32*(m : Int)) 0 0)
    (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
        first final (n+1))
  have direction:=tail_segment_direction T c hc a ha parent r registered run dep cont source
    m hm pre n hn cut index previous
  obtain ⟨rest,extended⟩:=tail_segment_extended run cont m hm
  have whole : tailNative run=pre++
      ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode run.parity run.finalState
          first final).map
        (translateMove (pos (32*(m : Int)) 0 0)))++rest := by
    calc
      tailNative run=pre++(tailSegment run m++tailSegments run m++tailHead run) := by
        simpa only [List.append_assoc] using cut
      _=_ := by rw [extended]; simp only [first,final,List.append_assoc]
  have nextBound : n+1<(Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode
      run.parity
      run.finalState first final).length := by
    rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves_length]
    omega
  have nativeLookup : (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode run.parity
      run.finalState first final)[n+1]?=some
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final (n+1)) := by
    simp only [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove,
        List.getElem?_eq_getElem nextBound,Option.getD_some]
  have lookup : (tailNative run)[r.index.val+1]?=some next := by
    rw [whole,index,show pre.length+n+1=pre.length+(n+1) by omega]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa only [List.length_map] using nextBound),
      List.getElem?_map,nativeLookup]
    rfl
  have move:=tail_segment_native_move run dep cont r source m pre n hn cut index
  have localEdge : nbr
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final n).1 out=
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final (n+1)).1 := by
    rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_position,
        Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_position]
    exact (Tile.Construction.Passes.Delay.SegmentIndexedGeometry.segment_edge_geometry first
        final n hn).1
  have edge : nbr r.position ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn out)=
      r.frame.place next.1 := by
    rw [Occurrence.position,move]
    change nbr (r.frame.place (Position.translate (pos (32*(m : Int)) 0 0)
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final n).1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out)=_
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,route_nbr_translate,localEdge]
    rfl
  obtain ⟨g,output,singleton⟩:=segment_edge_receiver_star run.mode run.parity run.finalState cont
    first final n hn r.frame.turn
  change (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
      run.finalState first final n).2 out=some g at output
  apply raw_tail_serial_node T c hc a ha parent r registered run dep cont source
    ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn out) next
        direction lookup edge
  refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r.frame.turn,?_,?_⟩
  · change r.localMove.2 _=_
    rw [move]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply]
    change ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
        run.finalState first final n).2 out).map _=_
    rw [output]
    rfl
  · rw [← Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
    exact singleton


private theorem head_source_lookup (run : DelayRun) (n : Nat) (hn : n<51) :
    (tailHead run)[n]?=some
      (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
          n) := by
  have length : (tailHead run).length=51:=by
    simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
        List.length_map,List.length_finRange,
      Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  unfold Tile.Construction.Passes.Delay.HeadIndexed.sourceMove
      Tile.Construction.Passes.Delay.HeadIndexed.sourceMoves
  change (tailHead run)[n]?=some (((tailHead run++[_])[n]?).getD _)
  rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
  rfl

private theorem tail_head_native_move (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<51) (cut : tailNative run=pre++tailHead run)
    (index : r.index.val=pre.length+n) :
    r.localMove=((Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity
        run.finalState n).1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
            n).2) := by
  have lookup : (tailNative run)[r.index.val]?=some
      (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
          n) := by
    rw [cut,index,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      head_source_lookup run n hn]
  have bound : r.index.val<(tailNative run).length:=(tailIndex run dep cont r source).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  rw [tail_source_move run dep cont r source]
  change ((tailNative run)[r.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (tailNative run)[r.index.val].2)=_
  rw [value]

private theorem tail_head_occupied_not_birth (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<51) (cut : tailNative run=pre++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1) 8 5))
    (q : Position 3) (occupied : q∈Tile.Construction.Passes.Delay.HeadConsumer.headOccupied
      run.mode run.parity run.finalState n) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply tail_segment_prefix run dep cont r source pre (tailHead run) [] n
    (by simpa only [List.append_nil] using cut) index
    (by simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
        List.length_map,List.length_finRange,
      Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega)
  change q∈({pos (-1) 8 5} : Finset (Position 3)) ∪
    (Finset.range n).image (fun j=>(Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode
        run.parity run.finalState j).1)
    at occupied
  rcases Finset.mem_union.mp occupied with initial | earlier
  · have hq : q=pos (-1) 8 5:=Finset.mem_singleton.mp initial
    cases last : pre.getLast? with
    | none => rw [last] at previous; cases previous
    | some v =>
      rw [last] at previous
      have vp : v.1=pos (-1) 8 5:=Option.some.inj previous
      exact List.mem_map.mpr ⟨v,List.mem_append_left _ (List.mem_of_getLast? last),vp.trans hq.symm⟩
  · obtain ⟨j,hj,he⟩:=Finset.mem_image.mp earlier
    have bound : j<n:=Finset.mem_range.mp hj
    let move:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity
        run.finalState j
    have member : move∈(tailHead run).take n := by
      apply List.mem_take_iff_getElem.mpr
      refine ⟨j,?_,?_⟩
      · simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
          List.length_map,List.length_finRange,
          Tile.Construction.Passes.Delay.HeadGeometry.head_length]
        omega
      · exact Option.some.inj ((List.getElem?_eq_getElem (by
          simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
              List.length_map,List.length_finRange,
            Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega)).symm.trans
                (head_source_lookup run j (by omega)))
    exact List.mem_map.mpr ⟨move,List.mem_append_right _ member,he⟩

private theorem tail_head_direction (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont) (pre : List (PhysicalMove 3 Label))
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0).length)
    (cut : tailNative run=pre++tailHead run) (index : r.index.val=pre.length+i.val)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1) 8 5)) :
    (raw.parent c).direction.opposite=(Tile.Construction.Family.FrameAction.standard String).rotDir
        r.frame.turn
      (Tile.Construction.Passes.Delay.HeadGeometry.headOutgoing i) := by
  have hn : i.val<51:=lt_of_lt_of_eq i.isLt Tile.Construction.Passes.Delay.HeadGeometry.head_length
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have move:=tail_head_native_move run dep cont r source pre i.val hn cut index
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  change ((Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
      i.val).2 d).map _=some label at face
  by_cases selected : d=Tile.Construction.Passes.Delay.HeadGeometry.headOutgoing i
  · exact he.trans (congrArg ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn) selected)
  · by_cases incoming : d=Tile.Construction.Passes.Delay.HeadGeometry.headIncoming i
    · have blocked:=Tile.Construction.Passes.Delay.HeadConsumer.head_predecessor_occupied run.mode
        run.parity run.finalState i
      have eqpos := Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
          run.finalState i
      have member : nbr (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity
          run.finalState i.val).1 d∈
          Tile.Construction.Passes.Delay.HeadConsumer.headOccupied run.mode run.parity
              run.finalState i.val := by
        rw [eqpos,incoming]
        exact blocked
      have occupied:=tail_head_occupied_not_birth (code:=code) (hcode:=hcode) (hseed:=hseed) run dep
          cont r source pre i.val hn cut index previous _ member
      have world : r.frame.place (nbr
          (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
              i.val).1 d)=
          (history.placement c).position := by
        rw [← Tile.Construction.Return.KeyedReturnContact.place_nbr]
        change nbr (r.frame.place (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode
            run.parity run.finalState i.val).1)
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d)=_
        rw [← he,position,Occurrence.position,move]
      exact False.elim (fresh (world ▸ occupied))
    · have empty:=Tile.Construction.Passes.Delay.HeadConsumer.head_other_empty run.mode run.parity
        run.key i d incoming selected
      rw [Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
          run.finalState i] at face
      change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode
          run.parity run.key
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
            run.key) (-1) 0 i d).map _=some label at face
      rw [empty] at face
      cases face


private theorem raw_tail_head_internal_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont) (pre : List (PhysicalMove 3 Label))
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0).length)
    (more : i.val+1<51) (cut : tailNative run=pre++tailHead run)
    (index : r.index.val=pre.length+i.val)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1) 8 5)) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  let out:=Tile.Construction.Passes.Delay.HeadGeometry.headOutgoing i
  let next:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
      (i.val+1)
  have bound : i.val<51:=by omega
  have nextBound : i.val+1<(Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
      0).length :=
    lt_of_lt_of_eq more Tile.Construction.Passes.Delay.HeadGeometry.head_length.symm
  let nextIndex : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
      0).length:=⟨i.val+1,nextBound⟩
  have direction:=tail_head_direction T c hc a ha parent r registered run dep cont source pre i cut
      index previous
  have lookup : (tailNative run)[r.index.val+1]?=some next := by
    rw [cut,index,show pre.length+i.val+1=pre.length+(i.val+1) by omega,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
          head_source_lookup run (i.val+1) more]
  have move:=tail_head_native_move run dep cont r source pre i.val bound cut index
  have nativeNow:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
      run.finalState i
  have nativeNext:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
      run.finalState nextIndex
  change next=_ at nativeNext
  have edge : nbr r.position ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn out)=
      r.frame.place next.1 := by
    rw [Occurrence.position,move,nativeNow,nativeNext]
    change nbr (r.frame.place (Tile.Construction.Passes.Delay.HeadGeometry.headPosition i))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out)=r.frame.place
          (Tile.Construction.Passes.Delay.HeadGeometry.headPosition nextIndex)
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
    exact congrArg r.frame.place (Tile.Construction.Passes.Delay.HeadGeometry.head_internal_geometry
        i nextBound).1
  have output:=Tile.Construction.Passes.Delay.HeadConsumer.head_output_face run.mode run.parity
      run.key i nextBound
  change Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode run.parity
      run.key
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
        run.key) (-1) 0 i out=_ at output
  have nativeReceiver:=Tile.Construction.Passes.Delay.HeadReceivers.delayFamily_headEdge_fibre
    run.mode run.parity run.finalState cont i nextBound
  have receiver:=star_singleton_of_native (.route run.mode run.parity run.key (.headEdge i.val))
    (by trivial) r.frame.turn out.opposite _ nativeReceiver
  apply raw_tail_serial_node T c hc a ha parent r registered run dep cont source
    ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn out) next
        direction lookup edge
  refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
    (.route run.mode run.parity run.key (.headEdge i.val)) r.frame.turn,?_,?_⟩
  · change r.localMove.2 _=_
    rw [move,nativeNow]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply]
    change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode run.parity
        run.key
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
          run.key) (-1) 0 i out).map _=_
    rw [output]
    rfl
  · rw [← Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
    rw [nativeNext]
    exact receiver

/-- The original tail's whole nonterminal source domain: the retained
fork, every reversed segment with its real join, and all internal heads.
The single final LU handoff is explicitly outside this internal lemma. -/
private theorem raw_tail_nonterminal_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont)
    (nonterminal : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  by_cases zero : r.index.val=0
  · exact raw_tail_zero_node T c hc a ha parent r registered run dep cont source zero
  · rcases tail_source_cut run dep cont r source zero with
      ⟨m,pre,n,hm,hn,cut,index,previous⟩ | ⟨pre,n,hn,cut,index,previous⟩
    · exact raw_tail_segment_node T c hc a ha parent r registered run dep cont source
        m hm pre n hn cut index previous
    · have length : (tailHead run).length=51:=by
        simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
            List.length_map,List.length_finRange,
          Tile.Construction.Passes.Delay.HeadGeometry.head_length]
      have sourceLength:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
      rw [tail_source_length] at sourceLength
      have more : n+1<51 := by
        have h : r.index.val+1<(tailNative run).length:=lt_of_lt_of_eq nonterminal sourceLength
        rw [cut,List.length_append,length,index] at h
        omega
      let i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
          0).length:=⟨n,by
        rw [Tile.Construction.Passes.Delay.HeadGeometry.head_length]
        omega⟩
      exact raw_tail_head_internal_node T c hc a ha parent r registered run dep cont source pre i
          more cut index previous


private def tailLastHead : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints
    (-1) 0).length :=
  ⟨50,lt_of_lt_of_eq (by decide : 50<51)
      Tile.Construction.Passes.Delay.HeadGeometry.head_length.symm⟩

private theorem tail_final_cut (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃pre, tailNative run=pre++tailHead run ∧ r.index.val=pre.length+50 ∧
      pre.getLast?.map Prod.fst=some (pos (-1) 8 5) := by
  have length : (tailHead run).length=51:=by
    simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
        List.length_map,List.length_finRange,
      Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  have sourceLength:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
  rw [tail_source_length] at sourceLength
  have lastNative : r.index.val+1=(tailNative run).length:=last.trans sourceLength
  have nonzero : r.index.val≠0 := by
    intro zero
    have split:=congrArg List.length (tail_source_decomposition run)
    simp only [List.length_append,List.length_singleton,length] at split
    omega
  rcases tail_source_cut run dep cont r source nonzero with
    ⟨m,pre,n,hm,hn,cut,index,previous⟩ | ⟨pre,n,hn,cut,index,previous⟩
  · have segmentLength : (tailSegment run m).length=78:=tail_segment_length run _ _
    rw [cut,List.length_append,List.length_append,List.length_append,segmentLength,length,index]
        at lastNative
    omega
  · rw [cut,List.length_append,length,index] at lastNative
    have hn50 : n=50:=by omega
    exact ⟨pre,cut,hn50 ▸ index,previous⟩

private theorem tail_final_move (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(pos (-1) 18 0,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
        r.frame.turn
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode run.parity
          run.key
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
            run.key) (-1) 0 tailLastHead)) := by
  obtain ⟨pre,cut,index,previous⟩:=tail_final_cut run dep cont r source last
  have move:=tail_head_native_move run dep cont r source pre 50 (by omega) cut index
  have native:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
      run.finalState tailLastHead
  change Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
      50=_ at native
  have point:=(Tile.Construction.Passes.Delay.HeadGeometry.head_final_geometry tailLastHead
    (by simp only [tailLastHead,Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega)).1
  rw [native] at move
  simpa only [point,DelayRun.key] using move

private theorem tail_next_control (run : DelayRun) (dep : TailDeposit run) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextState
        run.key=run.next.initial := by
  obtain ⟨ph,bit,first,final,key⟩:=dep
  have phase:=(Tile.Construction.Passes.Delay.AdjacentConsistent.actual_run_deposit_info run ph bit
      first final key).1
  change Tile.Construction.Passes.Delay.Control.startOf
    ((Tile.Construction.Passes.Delay.StructuralRouteContinuation.phaseOf run.key+1)%32) false=
      Tile.Construction.Passes.Delay.Word.passStart (run.generation+1)
  rw [key]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.phaseOf,
      Tile.Construction.Passes.Delay.Word.passStart,
    Nat.add_eq_zero,Nat.one_ne_zero,and_false,ite_false,phase]
  congr 1
  omega

private theorem tail_next_parity (run : DelayRun) : run.next.parity=run.parity.flip := by
  rcases run with ⟨w,f,mu,p,g⟩
  have h : g%2=0 ∨ g%2=1:=by omega
  rcases h with h | h
  · have hn : (g+1)%2=1:=by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]
  · have hn : (g+1)%2=0:=by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]

/-- The real next-generation source occurrence, with its complete original
word version and source frame. This constructs no future history node. -/
private theorem tail_next_target (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayTail run dep cont) (ref : EntryRef)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.predecessorPosition=r.position ∧
      nbr r.position zp=after.position ∧
      after.tile=Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.Driver.luTile run.mode run.parity.flip
          (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextState run.key)) := by
  have hw : run.word.bits≠[] := by
    have h:=r.nonemptyWord
    rw [source] at h
    exact h
  have sameLength : run.next.word.bits.length=run.word.bits.length := by
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
        (run.generation+1)).length=
      (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length
    rw [Tile.Construction.Passes.Delay.Word.stageRow_length,
        Tile.Construction.Passes.Delay.Word.stageRow_length]
  have nonempty : 0<run.next.word.bits.length := by
    rw [sameLength]
    exact List.length_pos_of_ne_nil hw
  have hwNext : run.next.word.bits≠[]:=List.ne_nil_of_length_pos nonempty
  let col : Fin run.next.word.bits.length:=⟨0,nonempty⟩
  let piece:=SourcePiece.delayStation run.next col
  have column : columnOrigin run.next.word.bits.length 0=pos 0 0 0 := by
    simpa [pos] using Tile.Construction.Dispatch.Cube.columnOrigin_coords run.next.word.bits.length
        0 nonempty
  have head : (piece.moves run.next.frame.turn).head?=some
      (pos (-1) 1 1,delayTile run.next.frame.turn
        (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity run.next.initial
            (run.next.word.bits[0]'nonempty) .lu)) := by
    change ((Tile.Construction.Passes.Delay.Station.stationPiece run.next.mode run.next.parity
      (Engine.stateAt (.delay run.next.initial) run.next.word.bits 0)
          (run.next.word.bits[0]'nonempty)).map
      (fun m=>(Position.translate (columnOrigin run.next.word.bits.length 0) m.1,
        delayTile run.next.frame.turn m.2))).head?=_
    rw [List.head?_map]
    rw [Tile.Construction.Arm.Parents.delay_station_head run.next.mode run.next.parity
      (Engine.stateAt (.delay run.next.initial) run.next.word.bits 0)
          (run.next.word.bits[0]'nonempty)]
    rw [column]
    simp only [Option.map_some,Prod.fst,Prod.snd]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> rfl
    · rfl
  have pieceNonempty : 0<(piece.moves run.next.frame.turn).length := by
    cases he : piece.moves run.next.frame.turn with
    | nil => rw [he] at head; cases head
    | cons x xs => simp
  let after : Occurrence:=⟨ref,r.ref,piece,run.next.frame,rfl,hwNext,
    ⟨0,pieceNonempty⟩,none,rfl⟩
  have afterMove : after.localMove=(pos (-1) 1 1,delayTile run.next.frame.turn
      (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity run.next.initial
          (run.next.word.bits[0]'nonempty) .lu)) := by
    change (piece.moves run.next.frame.turn)[0]'pieceNonempty=_
    have lookup := head
    rw [List.head?_eq_getElem?] at lookup
    exact Option.some.inj ((List.getElem?_eq_getElem pieceNonempty).symm.trans lookup)
  have frame : r.frame=run.frame := by
    have h:=r.frame_eq
    rw [source] at h
    exact h
  have move:=tail_final_move run dep cont r source last
  have old : r.position=r.frame.place (pos (-1) 18 0) := by rw [Occurrence.position,move]
  have predecessor : after.predecessorPosition=r.position := by
    change run.next.frame.place (Position.translate (columnOrigin run.next.word.bits.length 0)
        (pos (-1) 1 0))=r.position
    rw [column,Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame,← frame,old,
        Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,pos]
  have edge : nbr r.position zp=after.position := by
    change nbr r.position zp=run.next.frame.place after.localMove.1
    rw [afterMove,old,Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame,← frame,
        Tile.Construction.Tower.PredSeams.frame_shift_place]
    rw [← Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp r.frame.turn]
    change nbr (r.frame.place (pos (-1) 18 0)) (Tile.Construction.Family.OwnedFrame.turnJ
        r.frame.turn zp)=_
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,nbr,Direction.step,zp,pos,
      AxisSign.coefficient,Pi.single_apply]
  have hand : r.source.handoff r.frame=some (.outgoing after.source.context after.frame) := by
    rw [source]
    rfl
  refine ⟨after,SourceGraph.handoff r after hand last rfl rfl,rfl,rfl,rfl,predecessor,edge,?_⟩
  change after.localMove.2=_
  rw [afterMove]
  have turn : run.next.frame.turn=r.frame.turn := by rw [frame]; rfl
  rw [turn,tail_next_parity,← tail_next_control run dep]
  rfl




open Tile.Construction.Select.SeamLifts

private theorem raw_tail_final_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨pre,cut,index,previous⟩:=tail_final_cut run dep cont r source last
  have notMore :
      ¬tailLastHead.val+1<(Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
      0).length := by
    simp only [tailLastHead,Tile.Construction.Passes.Delay.HeadGeometry.head_length]
    omega
  have direction : (raw.parent c).direction.opposite=zp := by
    have h:=tail_head_direction T c hc a ha parent r registered run dep cont source pre tailLastHead
        cut index previous
    rw [(Tile.Construction.Passes.Delay.HeadGeometry.head_final_geometry tailLastHead notMore).2.1,
      Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp] at h
    exact h
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
    (history.placement c).tile (raw.parent c).direction.opposite at positive
  rw [direction] at position positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  let g : Label:=.north run.mode (.lo run.parity.flip
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextState run.key) 3)
  have output : r.tile zp=some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      g r.frame.turn) := by
    change r.localMove.2 zp=_
    rw [tail_final_move run dep cont r source last]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
    rw [show ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm zp=zp
        from by
      apply ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).injective
      rw [Equiv.apply_symm_apply,Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp]]
    rw [Tile.Construction.Passes.Delay.HeadConsumer.head_final_output run.mode run.parity run.key
        tailLastHead notMore]
    rfl
  have labelEq : label=Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
      r.frame.turn :=
    Option.some.inj (face.symm.trans output)
  obtain ⟨after,graph,href,hpar,none,pred,edge,tile⟩:=
    tail_next_target run dep cont r source (.birth (history.rank c)) last
  have child : (history.placement c).tile=after.tile := by
    have member:=Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
    rw [labelEq] at member
    change
        (history.placement
        c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r.frame.turn))
          at member
    rw [star_lo3_fibre] at member
    exact (Finset.mem_singleton.mp member).trans tile.symm
  have incoming : after.inputFace=zm := tail_input_of_neighbor after zm
    (by rw [pred,← edge]; exact nbr_nbr_opposite _ _)
  refine ⟨after,⟨graph,hpar,pred.symm,?_,?_⟩,href,hpar,none,
    Prod.ext (position.trans edge) child⟩
  · rw [incoming,← edge]; exact nbr_nbr_opposite _ _
  · refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r.frame.turn,?_,
      ?_⟩
    · rw [incoming,← child,← labelEq]; exact recv
    · rw [incoming]; exact output

/-- Every original retained DELAY tail ordinal is registered, including
the true next-generation station handoff with the original run.next word,
state, parity and frame. All blockers come from the actual earlier Tower. -/
theorem raw_delay_tail_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
  · exact raw_tail_nonterminal_node T c hc a ha parent r registered run dep cont source more
  · have last : r.index.val+1=(r.source.moves r.frame.turn).length := by
      have bound:=r.index.isLt
      omega
    exact raw_tail_final_node T c hc a ha parent r registered run dep cont source last

/-- The complete original delayTail parent group, with no additional
ownership, geometry, input-readiness or future-completion hypothesis. -/
theorem raw_delay_tail_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (dep : TailDeposit run)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayTail run dep cont) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,none,node⟩:=
    raw_delay_tail_node T c hc a ha parent r registered run dep cont source
  have binding:=(prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (outgoing_none_bound after c href none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered]; exact AuthSourceEdge.outgoing r after successor
  · intro d hd;cases hd

end
end Tile.Construction.Passes.Delay.TailRegistration
#print axioms Tile.Construction.Passes.Delay.TailRegistration.dly_key_ne_tdm
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdm_private_route_labels

#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdm_route_apart

#check Tile.Construction.Passes.Delay.TailRegistration.tdm_route_apart
#check Tile.Construction.Passes.Delay.TailRegistration.tdn_route_apart
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdn_route_apart

#check Tile.Construction.Passes.Delay.TailRegistration.dly_route_fibre
#print axioms Tile.Construction.Passes.Delay.TailRegistration.dly_route_preimage
#print axioms Tile.Construction.Passes.Delay.TailRegistration.dly_route_fibre

#check Tile.Construction.Passes.Delay.TailRegistration.new_retained_fibre_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.fresh_ne_route
#print axioms Tile.Construction.Passes.Delay.TailRegistration.new_retained_fibre_empty

#check Tile.Construction.Passes.Delay.TailRegistration.trv_retained_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.trv_source_apart
#print axioms Tile.Construction.Passes.Delay.TailRegistration.trv_retained_empty

#check Tile.Construction.Passes.Delay.TailRegistration.removed_no_retained
#print axioms Tile.Construction.Passes.Delay.TailRegistration.removed_no_retained

#check Tile.Construction.Passes.Delay.TailRegistration.tdm_retained_empty
#check Tile.Construction.Passes.Delay.TailRegistration.tdn_retained_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdm_source_apart
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdm_retained_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdn_source_apart
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdn_retained_empty

#check Tile.Construction.Passes.Delay.TailRegistration.catalog_retained_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.catalog_retained_empty

#check Tile.Construction.Passes.Delay.TailRegistration.q6e_old_retained_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.q6e_old_retained_empty

#check Tile.Construction.Passes.Delay.TailRegistration.z10b_retained_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.z10b_retained_empty

#check Tile.Construction.Passes.Delay.TailRegistration.lft_retained_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.lft_retained_empty

#check Tile.Construction.Passes.Delay.TailRegistration.star_retained_fibre
#print axioms Tile.Construction.Passes.Delay.TailRegistration.star_retained_fibre

#check Tile.Construction.Passes.Delay.TailRegistration.segment_edge_receiver_star
#print axioms Tile.Construction.Passes.Delay.TailRegistration.segment_edge_receiver_star

#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_zero_input_back

#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_station_writer
#print axioms Tile.Construction.Passes.Delay.TailRegistration.outgoing_stop_mem_Blk

#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_guide_not_birth

#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_first_two

#print axioms Tile.Construction.Passes.Delay.TailRegistration.raw_tail_zero_node

#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_source_cut
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_segment_prefix

#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_segment_native_move
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_segment_extended

#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_segment_occupied_not_birth

#print axioms Tile.Construction.Passes.Delay.TailRegistration.raw_tail_segment_node

#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_head_direction

#print axioms Tile.Construction.Passes.Delay.TailRegistration.raw_tail_nonterminal_node

#check @Tile.Construction.Passes.Delay.TailRegistration.raw_tail_nonterminal_node
#check @Tile.Construction.Passes.Delay.TailRegistration.tail_next_target
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tail_next_target

#check @Tile.Construction.Passes.Delay.TailRegistration.dly_lo_component_fibre
#print axioms Tile.Construction.Passes.Delay.TailRegistration.dly_lo_preimage
#print axioms Tile.Construction.Passes.Delay.TailRegistration.dly_lo_component_fibre

#print axioms Tile.Construction.Passes.Delay.TailRegistration.lft_lo3_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdn_lo3_empty

#check @Tile.Construction.Passes.Delay.TailRegistration.trv_lo3_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.trv_lo3_source_apart
#print axioms Tile.Construction.Passes.Delay.TailRegistration.trv_lo3_empty

#check @Tile.Construction.Passes.Delay.TailRegistration.tdm_route_zlo3
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdm_route_zlo3

#check @Tile.Construction.Passes.Delay.TailRegistration.catalog_lo3_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.catalog_lo3_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.q6e_lo3_empty

#check @Tile.Construction.Passes.Delay.TailRegistration.tdm_lo3_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.tdm_lo3_empty
#check @Tile.Construction.Passes.Delay.TailRegistration.z10b_lo3_empty
#print axioms Tile.Construction.Passes.Delay.TailRegistration.z10b_lo3_empty

#check @Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre
#print axioms Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre
#check @Tile.Construction.Passes.Delay.TailRegistration.raw_delay_tail_node
#check @Tile.Construction.Passes.Delay.TailRegistration.raw_delay_tail_admitted
#print axioms Tile.Construction.Passes.Delay.TailRegistration.raw_delay_tail_node
#print axioms Tile.Construction.Passes.Delay.TailRegistration.raw_delay_tail_admitted

#check @Tile.Construction.Passes.Delay.TailRegistration.z10_seed_apart
#print axioms Tile.Construction.Passes.Delay.TailRegistration.z10_seed_apart

#check @Tile.Construction.Passes.Delay.TailRegistration.z10_drop_apart
#print axioms Tile.Construction.Passes.Delay.TailRegistration.z10_drop_apart

#check @Tile.Construction.Passes.Delay.TailRegistration.z10_core_apart
#print axioms Tile.Construction.Passes.Delay.TailRegistration.z10_core_apart
