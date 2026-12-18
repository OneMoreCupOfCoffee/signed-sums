import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.BigOperators.Fin

/-!
Can signed sums achieve a constant fraction of the largest point mass?
Here the multiplier C may be any natural number. The integer law may
depend on C, but the number of draws and the coefficients stay fixed.
-/
namespace Amplification
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def separation : Prop :=
  ∀ C : ℕ, ∃ (m : ℕ) (P : Measure (Fin 3 → Fin m → Fin 7))
    (X : Fin 3 → (Fin 3 → Fin m → Fin 7) → ℤ) (f : (Fin m → Fin 7) → ℤ),
    0 < m ∧ IsProbabilityMeasure P ∧
    (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ (∀ i j, IdentDistrib (X i) (X j) P P) ∧
    Function.Injective f ∧ (∀ i ω, X i ω = f (ω i)) ∧
    (∀ i u, P {ω | X i ω = f u} = 1 / (7^m)) ∧
    P {ω | X 0 ω + X 1 ω - 2 * X 2 ω = 0} = 17^m / 343^m ∧
    P {ω | X 0 ω + X 1 ω - X 2 ω = 0} = 16^m / 343^m ∧
    (∀ w : Fin 3 → ℤ, (∀ i, w i = 1 ∨ w i = -1) →
      (⨆ k : ℤ, P {ω | (∑ i, w i * X i ω) = k}) ≤ 16^m / 343^m) ∧
    (C : ℝ≥0∞) * (16^m / 343^m) < 17^m / 343^m

#print axioms separation
end Amplification
