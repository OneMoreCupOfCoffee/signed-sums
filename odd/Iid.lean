import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
Three independent copies of a finite atomic integer-valued law. The
probability of any event is an explicit sum over ordered triples.
The encoding into integers need not be injective.
-/
namespace OddIid
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section

abbrev Ω (α : Type) := Fin 3 → α

variable {α : Type}

def X (f : α → ℤ) (i : Fin 3) (ω : Ω α) := f (ω i)

def triple : (α × α × α) ≃ Ω α where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun ω := (ω 0, ω 1, ω 2)
  left_inv _ := rfl
  right_inv ω := by
    funext i
    fin_cases i <;> rfl

variable [MeasurableSpace α]

def base (p : α → ℝ≥0∞) : Measure α :=
  Measure.sum (fun a => p a • Measure.dirac a)

def μ (p : α → ℝ≥0∞) : Measure (Ω α) :=
  Measure.pi (fun _ : Fin 3 => base p)

variable [Fintype α] (p : α → ℝ≥0∞) (hp : (∑ i, p i) = 1)

include hp in
theorem base_probability : IsProbabilityMeasure (base p) := by
  have h : HasSum p 1 := hp ▸ hasSum_fintype p
  exact h.isProbabilityMeasure_sum_dirac_ennreal (d:=id)

include hp in
theorem probability : IsProbabilityMeasure (μ p) := by
  let _ := base_probability p hp
  unfold μ
  infer_instance

variable [MeasurableSingletonClass α]

theorem measurable_X (f : α → ℤ) (i : Fin 3) : Measurable (X f i) :=
  (measurable_of_countable f).comp (measurable_pi_apply i)

theorem base_atom (a : α) : base p {a} = p a := by
  classical
  simp [base, Set.indicator_apply]

include hp

theorem independent (f : α → ℤ) : iIndepFun (X f) (μ p) := by
  let _ := base_probability p hp
  exact iIndepFun_pi (μ:=fun _ : Fin 3 => base p) (X:=fun _ => f)
    (fun _ => (measurable_of_countable f).aemeasurable)

theorem marginal (f : α → ℤ) (i : Fin 3) :
    (μ p).map (X f i) = (base p).map f := by
  let _ := base_probability p hp
  change (μ p).map (f ∘ Function.eval i) = _
  rw [← Measure.map_map (measurable_of_countable f) (measurable_pi_apply i)]
  exact congrArg (fun ν : Measure α => ν.map f)
    (measurePreserving_eval (fun _ : Fin 3 => base p) i).map_eq

theorem same_law (f : α → ℤ) (i j : Fin 3) :
    (μ p).map (X f i) = (μ p).map (X f j) :=
  (marginal p hp f i).trans (marginal p hp f j).symm

theorem ident (f : α → ℤ) (i j : Fin 3) :
    IdentDistrib (X f i) (X f j) (μ p) (μ p) :=
  ⟨(measurable_X f i).aemeasurable, (measurable_X f j).aemeasurable, same_law p hp f i j⟩

theorem atom (ω : Ω α) : μ p {ω} = p (ω 0)*p (ω 1)*p (ω 2) := by
  let _ := base_probability p hp
  rw [μ,Measure.pi_singleton,Fin.prod_univ_three,base_atom,base_atom,base_atom]

theorem event (E : Ω α → Prop) [DecidablePred E] :
    μ p {ω | E ω} = ∑ x, ∑ y, ∑ z, if E ![x,y,z] then p x * p y * p z else 0 := by
  have eq : {ω | E ω} = (↑(univ.filter E) : Set (Ω α)) := by ext; simp
  rw [eq, ← sum_measure_singleton, sum_filter]
  rw [← Equiv.sum_comp (triple (α:=α)) (fun ω => if E ω then μ p {ω} else 0)]
  simp only [Fintype.sum_prod_type,atom p hp]
  rfl

#print axioms base_probability
#print axioms probability
#print axioms measurable_X
#print axioms base_atom
#print axioms independent
#print axioms marginal
#print axioms same_law
#print axioms ident
#print axioms atom
#print axioms event
end
end OddIid
