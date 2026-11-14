/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PassProgram
public import Tile.ATAM.Locality

@[expose] public section


/-!
# Post-phase commit authorization over a pass program

BOARD P12's temporal obligation ("commit before publish") is a strengthening of
`PassProgram.wholeBlock_mem_or_handoff` by one monotone invariant, not a new
composition semantics.  Fix a phase predicate `Post` on control nodes (for R5:
true from the first successful post-SELECT control through FUP/FAN/OUT/LIFT/
TRAVEL/DELAY/TDN) and a state predicate `Committed` (for R5:
`∃ t, layout.decode st.1 = some t`).  Given

* `Post` is forward closed along the control graph (`hpost_next`);
* crossing the unique `¬Post → Post` boundary at a seam forces `Committed`
  (`hboundary`) — this is the one construction-specific event (for R5, the
  physical SELECT take-commit theorem);
* `Committed` is monotone along raw-assembly extension, `decode_mono` style
  (`hmono`) — not merely along one physical step, so the same hypothesis
  covers both the finite induction below and the omega-limit corollaries;
* the program's own first control is `Post`-safe (`hfirst`) — normally vacuous
  when `P.first` is pre-commit (e.g. SELECT), discharged by a seed-branch
  commit theorem for a seed-root tail program;

every finite production is active in some reachable pass carrying the
implication `Post c → Committed st`, or lies beyond a ready leaf carrying the
same implication.  This is exactly `wholeBlock_mem_or_handoff`, generalized:
`ActiveAuthorized`/`ReadyAuthorized` are `Active`/`Ready` plus that one extra
field, and the proof is the same `FiniteProduces` induction with the extra
invariant threaded through `normalize`'s zero-step seam.

Do not state this only over `Reach`: `Reach` carries no physical state, so
`Post c → Committed st` is not even well typed there.  The theorem below
carries `st` throughout, following `InPass`.

Committed is deliberately not claimed unconditionally at every `InPass`
witness of a `Post` control: `DeclaredPass.At` classifiers are not assumed
globally exclusive, so an arbitrary witness could come from outside the
executed history.  The authorization instead travels with the specific
witness the induction builds, exactly as the finite/ready disjunction of
`wholeBlock_mem_or_handoff` does.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label} (P : PassProgram S)
variable (Post : P.Control → Prop) (Committed : S.State → Prop)

namespace PassProgram

/-- **Active, with commit authorization.**  In some active phase of some
reachable pass, carrying the extra implication `Post c → Committed st`. -/
def ActiveAuthorized (st : S.State) : Prop :=
  ∃ c L q, P.InPass c L q st ∧ (P.pass c).done q = none ∧ (Post c → Committed st)

/-- **Ready, with commit authorization.** -/
def ReadyAuthorized (r : P.Result) (st : S.State) : Prop :=
  ∃ c L q o, P.InPass c L q st ∧ (P.pass c).done q = some o ∧ P.next c o = Sum.inr r ∧
    (Post c → Committed st)

variable {Post Committed}

/-- Forgetting the authorization recovers the plain `Active` witness. -/
theorem ActiveAuthorized.active {st : S.State} (h : ActiveAuthorized P Post Committed st) :
    P.Active st :=
  let ⟨c, L, q, hin, hdone, _⟩ := h
  ⟨c, L, q, hin, hdone⟩

/-- Forgetting the authorization recovers the plain `Ready` witness. -/
theorem ReadyAuthorized.ready {r : P.Result} {st : S.State}
    (h : ReadyAuthorized P Post Committed r st) : P.Ready r st :=
  let ⟨c, L, q, o, hin, hdone, hnext, _⟩ := h
  ⟨c, L, q, o, hin, hdone, hnext⟩

variable (Post Committed)

/-- **`Post` is forward closed along `Reach`.**  If the program starts inside
`Post` (`hc0 : Post P.first`), every reachable control is `Post`.  This is the
control-graph-only half of `hpost_next`; it needs no physical state and is the
generic sense in which "the post phase is closed under the program's
successor relation" holds along an actual reachable chain. -/
theorem post_of_reach
    (hpost_next : ∀ c o c', Post c → P.next c o = Sum.inl c' → Post c')
    (hc0 : Post P.first) {c : P.Control} {L : Ledger d} (h : P.Reach c L) : Post c := by
  induction h with
  | first => exact hc0
  | step o hr hnext ih => exact hpost_next _ o _ ih hnext

/-- **The authorized normalization step.**  Same induction as `normalize`
(`Tile.ATAM.PassProgram`), carrying one extra invariant `Post c → Committed st`
through every zero-step seam.  At a seam `c → c'`: if `Post c` already held,
the state is unchanged (`hcom` still applies); otherwise the seam must be the
`¬Post → Post` boundary and `hboundary` supplies `Committed` directly from the
predecessor's declared exit.  `hpost_next` is carried as a hypothesis to match
the source analysis §3's minimal generic set exactly, even though this particular
implication-carrying invariant does not need it to type-check (the `by_cases`
on `Post c` covers both the `Post`-preserved and boundary-crossing seams
without deriving `Post c'` first); it is genuinely consumed by `post_of_reach`
above, which is the control-graph-only reading of "post controls are forward
closed." -/
theorem normalizeAuthorized (hs : P.Sound)
    (hpost_next : ∀ c o c', Post c → P.next c o = Sum.inl c' → Post c')
    (hboundary : ∀ c o c' st, ¬ Post c → Post c' → P.next c o = Sum.inl c' →
      S.Producible st → ((P.pass c).exit o).Holds st → Committed st)
    (hmono : ∀ {a b : S.State}, Configuration.IsSubconfiguration a.1 b.1 →
      Committed a → Committed b) :
    ∀ n c, P.rank c = n → ∀ L q st, S.Producible st → P.InPass c L q st →
      (Post c → Committed st) →
      ActiveAuthorized P Post Committed st ∨ ∃ r, ReadyAuthorized P Post Committed r st := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih c hc L q st hprod hin hcom
  cases hdone : (P.pass c).done q with
  | none => exact Or.inl ⟨c, L, q, hin, hdone, hcom⟩
  | some o =>
    cases hnext : P.next c o with
    | inr r => exact Or.inr ⟨r, c, L, q, o, hin, hdone, hnext, hcom⟩
    | inl c' =>
      have hexit := (P.pass c).done_exit q st o hin.2.1 hdone
      have hreach : P.Reach c' (L.advance ((P.pass c).effect o)) :=
        PassProgram.Reach.step o hin.1 hnext
      have hL : (L.advance ((P.pass c).effect o)).Holds st.1 :=
        Ledger.holds_advance_of_frame hin.2.2 ((P.pass c).done_must q st o hin.2.1 hdone)
      obtain ⟨hfr, hex⟩ := hs.port c o c' hnext st hprod hexit.2.1 hexit.2.2
      have hentry : (P.pass c').entry.Holds st :=
        ⟨CutNeed.holds_of_ledger hL (hs.covers _ _ hreach), hfr, hex⟩
      have hat := (P.pass c').start_at st hprod hentry
      have hcom' : Post c' → Committed st := fun hpc' => by
        by_cases hpc : Post c
        · exact hcom hpc
        · exact hboundary c o c' st hpc hpc' hnext hprod hexit
      exact ih (P.rank c') (hc ▸ P.rank_next c o c' hnext) c' rfl _ _ st hprod
        ⟨hreach, hat, hL.frame _⟩ hcom'

/-- **The whole-block phase theorem, authorized (the source analysis §3, schematic
lemma).**  From a producible state meeting the first entry cut and the
initial ledger, every finite production is active in some reachable pass
carrying `Post c → Committed st`, or lies beyond a ready leaf carrying the
same implication for its completing pass.  `hfirst` is the base case: it is
normally vacuous (`P.first` pre-commit, e.g. SELECT) and is discharged by a
seed-branch commit theorem only for a seed-root tail program. -/
theorem wholeBlock_mem_or_handoff_authorized (hs : P.Sound)
    (hpost_next : ∀ c o c', Post c → P.next c o = Sum.inl c' → Post c')
    (hboundary : ∀ c o c' st, ¬ Post c → Post c' → P.next c o = Sum.inl c' →
      S.Producible st → ((P.pass c).exit o).Holds st → Committed st)
    (hmono : ∀ {a b : S.State}, Configuration.IsSubconfiguration a.1 b.1 →
      Committed a → Committed b)
    (I : S.State → Prop) (hI : ∀ x y, I x → S.OneStep x y → I y)
    (hadm : ∀ c st, I st → (P.pass c).Admitted st)
    {st₀ st : S.State} (hI₀ : I st₀)
    (hprod : S.Producible st₀) (hentry : (P.pass P.first).entry.Holds st₀)
    (hinit : P.init.Holds st₀.1) (hfirst : Post P.first → Committed st₀)
    (h : S.FiniteProduces st₀ st) :
    ActiveAuthorized P Post Committed st ∨
      ∃ r leaf, ReadyAuthorized P Post Committed r leaf ∧ S.FiniteProduces leaf st := by
  change Relation.ReflTransGen S.OneStep st₀ st at h
  induction h with
  | refl =>
      rcases normalizeAuthorized P Post Committed hs hpost_next hboundary hmono _ P.first rfl
          P.init _ st₀ hprod
          ⟨PassProgram.Reach.first, (P.pass P.first).start_at st₀ hprod hentry, hinit.frame _⟩
          hfirst with
        h | ⟨r, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, st₀, hr, Relation.ReflTransGen.refl⟩
  | @tail mid fin hchain hstep ih =>
      have hmid : S.Producible mid := producible_finiteProduces hprod hchain
      have hfin : S.Producible fin := producible_oneStep hmid hstep
      have hImid : I mid := PassProgram.closed_of_reflTransGen I hI hI₀ hchain
      rcases ih with ⟨c, L, q, ⟨hreach, hat, hF⟩, hdone, hcom⟩ | ⟨r, leaf, hr, hbeyond⟩
      · have hadm' := hadm c mid hImid
        obtain ⟨q', hat'⟩ := (P.pass c).phase_of_step q mid fin hdone hadm' hat hstep
        have hF' := (P.pass c).frame_step hdone hadm' hat (hs.guard c L hreach) hF hstep
        have hcom' : Post c → Committed fin := fun hpc =>
          hmono hstep.isSubconfiguration (hcom hpc)
        rcases normalizeAuthorized P Post Committed hs hpost_next hboundary hmono _ c rfl L q'
            fin hfin ⟨hreach, hat', hF'⟩ hcom' with
          h | ⟨r, hr⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, fin, hr, Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨r, leaf, hr, Relation.ReflTransGen.tail hbeyond hstep⟩

/-! ## From phase authorization to `PublishAuthorized`

The witness `wholeBlock_mem_or_handoff_authorized` returns already carries
`Post c → Committed st` for its own active/ready pass.  Turning this into "no
enabled placement inside a `Post` pass precedes commitment" needs one more
I2-style ownership fact — that the *specific* active pass owning a cell (or
carrying a completed outcome) is the `Post` one — since `DeclaredPass.At`
classifiers are not assumed globally exclusive (the source analysis §3).  The two
corollaries below take that ownership fact as an explicit hypothesis, so the
caller supplies only the physical fact that a placement belongs to a `Post`
pass's own region. -/

/-- **`PublishAuthorized`, phase form.**  If every `InPass` witness active at
`st` (in particular, the one about to place a tile) has `Post`, the active
witness carried by `ActiveAuthorized` gives `Committed st`. -/
theorem committed_of_activeAuthorized_post {st : S.State}
    (h : ActiveAuthorized P Post Committed st)
    (howns : ∀ c L q, P.InPass c L q st → (P.pass c).done q = none → Post c) :
    Committed st := by
  obtain ⟨c, L, q, hin, hdone, hcom⟩ := h
  exact hcom (howns c L q hin hdone)

/-- **`PublishAuthorized`, placement form.**  Unpacked at one concrete
`InPass` witness (exactly what `ActiveAuthorized` bundles): if that pass's
control is `Post` and cell `p` — the one about to receive a legal attachment,
`p ∈ (P.pass c).mayWrite` — is inside its effect, the current state is already
`Committed`.  This is R5 criterion 5 in generic form: every placement inside
a `Post` pass's effect happens in a `Committed` state, not merely the pass's
terminal move. -/
theorem committed_of_canAttach_post {st : S.State} {c : P.Control} {L : Ledger d}
    {q : (P.pass c).Phase} {p : Position d} {t : TileType d (GluePort Label)}
    (hin : P.InPass c L q st) (hdone : (P.pass c).done q = none)
    (hcom : Post c → Committed st) (hpost : Post c)
    (_hp : p ∈ (P.pass c).mayWrite) (_hattach : S.CanAttach st p t) :
    Committed st :=
  hcom hpost

/-! ## Omega-limit corollaries

`Committed`'s `IsSubconfiguration`-monotonicity (`hmono`) is exactly what
`decode_mono` gives for the physical R5 instance, and it is already stated at
the raw-assembly level rather than only along one `OneStep`.  So it composes
directly with `stage_le_limitRaw`: no fairness assumption is needed to carry a
finite-stage commit to the omega limit, and `canAttach_eventually_of_limit`
pulls a limit-enabled attachment back to a finite stage where the ownership
hypothesis can be checked. -/

/-- **A finite-stage commit survives to the omega limit.**  Immediate from
`hmono` and `System.OmegaSequence.stage_le_limitRaw`: every finite stage is a
sub-assembly of the limit, so a `decode_mono`-style predicate transports
without any fairness hypothesis. -/
theorem committed_limit_of_committed_stage
    (hmono : ∀ {a b : S.State}, Configuration.IsSubconfiguration a.1 b.1 →
      Committed a → Committed b)
    {initial : S.State} (run : S.OmegaSequence initial) {n : ℕ}
    (h : Committed (run.state n)) : Committed (run.limitState S) :=
  hmono (run.stage_le_limitRaw S n) h

/-- **A limit-enabled attachment is committed if it would be committed at the
finite stage that already enables it.**  `canAttach_eventually_of_limit` pulls
`CanAttach` at the limit back to every sufficiently late finite stage
(`Tile.ATAM.Locality`); apply the pointwise hypothesis there and push the
resulting finite-stage commit back up with `hmono`. No fairness is used: the
witness stage is produced by finite locality of the attachment test, not by
any assumption that the run eventually does anything in particular. -/
theorem canAttach_committed_of_limit
    (hmono : ∀ {a b : S.State}, Configuration.IsSubconfiguration a.1 b.1 →
      Committed a → Committed b)
    {initial : S.State} (run : S.OmegaSequence initial)
    {p : Position d} {t : TileType d (GluePort Label)}
    (hattach : S.CanAttach (run.limitState S) p t)
    (hcommit : ∀ n, S.CanAttach (run.state n) p t → Committed (run.state n)) :
    Committed (run.limitState S) := by
  obtain ⟨N, hN⟩ := System.OmegaSequence.canAttach_eventually_of_limit S run hattach
  exact hmono (run.stage_le_limitRaw S N) (hcommit N (hN N le_rfl))

end PassProgram
end ATAM
end Tile

#print axioms Tile.ATAM.PassProgram.post_of_reach
#print axioms Tile.ATAM.PassProgram.normalizeAuthorized
#print axioms Tile.ATAM.PassProgram.wholeBlock_mem_or_handoff_authorized
#print axioms Tile.ATAM.PassProgram.committed_of_activeAuthorized_post
#print axioms Tile.ATAM.PassProgram.committed_limit_of_committed_stage
#print axioms Tile.ATAM.PassProgram.canAttach_committed_of_limit
