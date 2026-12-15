import Mathlib

open Finset

variable {α : Type} [DecidableEq α]

inductive DubinPeled.Atomic (d : ℕ) : Finset α → Finset (Finset α) → Prop where
  | leaf (V : Finset α) (size : V.card = d + 1) : DubinPeled.Atomic d V {V}
  | split {U V : Finset α} {F H : Finset (Finset α)}
      (left : DubinPeled.Atomic d U F) (right : DubinPeled.Atomic d V H)
      (overlap : (U ∩ V).card = d) : DubinPeled.Atomic d (U ∪ V) (F ∪ H)


noncomputable def coreCount (d k : ℕ) : ℕ :=
  ({F : Finset (Finset (Fin k)) | DubinPeled.Atomic d Finset.univ F ∧
    ∀ v : Fin k, 2 ≤ (F.filter (v ∈ ·)).card} : Set _).ncard

noncomputable def graphCount (d k : ℕ) : ℕ :=
  ({G : SimpleGraph (Fin k) | G.edgeSet.ncard = d*k - Nat.choose (d+1) 2 ∧
    ∀ v, d+1 ≤ (G.neighborSet v).ncard} : Set _).ncard

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ ν : ℝ, 0 < ν ∧ ∃ N : ℕ, ∀ k ≥ N,
    (coreCount d k : ℝ) ≤ Real.exp (-ν * k) * graphCount d k