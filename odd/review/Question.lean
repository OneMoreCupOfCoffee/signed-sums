import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.BigOperators.Fin

/-!
Necessary scalar three-variable instance of Juškevičius and Kurauskas,
Conjecture 1, arXiv:1912.08770v2, §5. We use a supremum for the maximum.
Any maximum equals the supremum, so failure here suffices.
-/
namespace Review
open MeasureTheory ProbabilityTheory

def question : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 3 → Ω → ℤ),
    (∀ i, Measurable (X i)) →
    iIndepFun X P →
    (∀ i j, IdentDistrib (X i) (X j) P P) →
    ∃ w : Fin 3 → ℤ, (∀ i, w i = 1 ∨ w i = -1) ∧
      ∀ a : Fin 3 → ℝ, (∀ i, a i ≠ 0) →
      ∀ x : ℝ, P {ω | (∑ i, a i * (X i ω : ℝ)) = x} ≤
        ⨆ k : ℤ, P {ω | (∑ i, w i * X i ω) = k}

end Review
