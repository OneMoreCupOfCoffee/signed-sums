import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Exact integer counts for three independent observations from the
same seven-point law. No generated certificate tables.
-/
namespace OddCounts
open Finset

def label (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | 3 => 15
  | 4 => 16
  | 5 => 17
  | _ => 30

def hits (a b c t : ℤ) : ℕ :=
  ∑ x, ∑ y, ∑ z,
    if a*label x+b*label y+c*label z=t then 1 else 0

def seven (h : Fin 7 → ℕ) := h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + h 6)))))

theorem seven_sum (f : Fin 7 → ℕ) : ∑ i, f i = seven f := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def quick (c t : ℤ) : ℕ :=
  seven fun x => seven fun y => seven fun z =>
    if label x + label y + c*label z=t then 1 else 0

theorem quick_hits (c t : ℤ) : hits 1 1 c t = quick c t := by
  simp only [hits,one_mul,seven_sum,quick]

theorem range_label : ∀ i, 0 ≤ label i ∧ label i ≤ 30 := by decide +kernel

theorem injective_label : Function.Injective label := by
  have h : ∀ i j, label i = label j → i = j := by decide +kernel
  exact fun i j => h i j

theorem improved : hits 1 1 (-2) 0 = 17 := by
  rw [quick_hits]
  decide +kernel

theorem plus_eq : hits 1 1 1 38 = 15 := by
  rw [quick_hits]
  decide +kernel

theorem mixed_eq : hits 1 1 (-1) 0 = 16 := by
  rw [quick_hits]
  decide +kernel

#print axioms seven_sum
#print axioms quick_hits
#print axioms injective_label
#print axioms range_label
#print axioms improved
#print axioms plus_eq
#print axioms mixed_eq
end OddCounts
