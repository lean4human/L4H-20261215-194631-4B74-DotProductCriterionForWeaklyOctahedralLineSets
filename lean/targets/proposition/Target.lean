import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Data.Set.Card

def sameOctant56328 (S : Set (Projectivization ℝ (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ∀ p ∈ S,
    (∀ i, 0 ≤ inner ℝ (b i) p.rep) ∨ (∀ i, inner ℝ (b i) p.rep ≤ 0)

def weakOctant56328 (S : Set (Projectivization ℝ (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  ∀ T ⊆ S, T.ncard = 3 → sameOctant56328 T

def wishpool_target_prop : Prop :=
  ∀ S : Set (Projectivization ℝ (EuclideanSpace ℝ (Fin 3))),
    weakOctant56328 S ↔
    ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
      0 ≤ inner ℝ p.rep q.rep * inner ℝ p.rep r.rep * inner ℝ q.rep r.rep
