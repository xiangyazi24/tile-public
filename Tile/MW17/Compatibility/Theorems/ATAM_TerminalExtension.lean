/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.TerminalExtension

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_exists_enabledCandidate_iff_not_terminal (S : System d Label)
    (state : S.State) : Prop :=
    (∃ candidate : S.Candidate, candidate.Enabled S state) ↔
      ¬S.Terminal state
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_candidateCode_injective (S : System d Label) : Prop :=
    Function.Injective S.candidateCode
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_exists_enabledCode (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) : Prop :=
    ∃ priority : ℕ, ∃ candidate : S.Candidate,
      S.candidateCode candidate = priority ∧ candidate.Enabled S state
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_selectedCandidate_code (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) : Prop :=
    S.candidateCode (S.selectedCandidate state h) =
      S.selectedPriority state h
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_selectedCandidate_enabled (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) : Prop :=
    (S.selectedCandidate state h).Enabled S state
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_selectedCandidate_min (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state)
    (candidate : S.Candidate) (henabled : candidate.Enabled S state) : Prop :=
    S.candidateCode (S.selectedCandidate state h) ≤
      S.candidateCode candidate
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_greedyAdvance_of_enabled (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) : Prop :=
    S.greedyAdvance state =
      S.attachState state (S.selectedCandidate state h).1
        (S.selectedCandidate state h).2.1
        (S.selectedCandidate_enabled state h)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_oneStep_greedyAdvance (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) : Prop :=
    S.OneStep state (S.greedyAdvance state)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_greedyAdvance_of_terminal (S : System d Label) (state : S.State)
    (h : S.Terminal state) : Prop := S.greedyAdvance state = state
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_greedyState_zero (S : System d Label) (initial : S.State) : Prop :=
    S.greedyState initial 0 = initial
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_greedyState_succ (S : System d Label) (initial : S.State) (n : ℕ) : Prop :=
    S.greedyState initial (n + 1) =
      S.greedyAdvance (S.greedyState initial n)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_finiteProduces_greedyState (S : System d Label) (initial : S.State)
    (n : ℕ) (hbefore : ∀ k, k < n → ¬S.Terminal (S.greedyState initial k)) : Prop :=
    S.FiniteProduces initial (S.greedyState initial n)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_finite_terminalExtension_of_exists (S : System d Label)
    (initial : S.State)
    (hexists : ∃ n, S.Terminal (S.greedyState initial n)) : Prop :=
    ∃ finish : S.State,
      S.FiniteProduces initial finish ∧ S.Terminal finish
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_enabledCandidate_greedyState_of_never_terminal
    (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) (n : ℕ) : Prop :=
    ∃ candidate : S.Candidate,
      candidate.Enabled S (S.greedyState initial n)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_greedyChoice_enabled (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) (n : ℕ) : Prop :=
    (S.greedyChoice initial hnever n).Enabled S
      (S.greedyState initial n)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_greedyChoice_min (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) (n : ℕ)
    (candidate : S.Candidate)
    (henabled : candidate.Enabled S (S.greedyState initial n)) : Prop :=
    S.candidateCode (S.greedyChoice initial hnever n) ≤
      S.candidateCode candidate
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_greedyChoice_placed_next (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) (n : ℕ) : Prop :=
    (S.greedyState initial (n + 1)).1
        (S.greedyChoice initial hnever n).1 =
      some (S.greedyChoice initial hnever n).2.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_greedyChoice_ne_of_lt (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n))
    {m n : ℕ} (hmn : m < n) : Prop :=
    S.greedyChoice initial hnever m ≠
      S.greedyChoice initial hnever n
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_greedyOmega_limit_terminal (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) : Prop :=
    S.Terminal ((S.greedyOmega initial hnever).limitState S)
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_omega_terminalExtension_of_never (S : System d Label)
    (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) : Prop :=
    ∃ finish : S.State,
      S.OmegaProduces initial finish ∧ S.Terminal finish
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_exists_terminalExtension (S : System d Label) (initial : S.State) : Prop :=
    ∃ finish : S.State,
      S.Produces initial finish ∧ S.Terminal finish
end
end Tile.ATAM.System

