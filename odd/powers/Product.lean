import AllSigns
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi

/-!
Each coordinate chooses its ordered triple independently. These lemmas
count solutions with a prescribed vector of targets. Integer encodings
require a separate argument to rule out carries.
-/
namespace OddPower
open Finset OddCounts

abbrev Dig (m : ℕ) := Fin m → Fin 7

def ways (m : ℕ) (a b c : ℤ) (t : Fin m → ℤ) : ℕ :=
  ∑ x : Dig m, ∑ y : Dig m, ∑ z : Dig m,
    if ∀ i, a * label (x i) + b * label (y i) + c * label (z i) = t i then 1 else 0

theorem factor (m : ℕ) (a b c : ℤ) (t : Fin m → ℤ) :
    ways m a b c t = ∏ i, hits a b c (t i) := by
  simp only [ways,hits,Fintype.prod_sum,Fintype.prod_boole]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  split <;> rfl

theorem better (m : ℕ) : ways m 1 1 (-2) (fun _ => 0) = 17^m := by
  rw [factor]
  simp only [improved,prod_const,card_univ,Fintype.card_fin]

theorem signed (m : ℕ) {a b c : ℤ} (ha : sign a) (hb : sign b) (hc : sign c)
    (t : Fin m → ℤ) : ways m a b c t ≤ 16^m := by
  rw [factor]
  have le := prod_le_prod₀ (s:=univ) (fun i _ => Nat.zero_le (hits a b c (t i)))
    (fun i _ => all_signed ha hb hc (t i))
  simpa only [prod_const,card_univ,Fintype.card_fin] using le

theorem attained (m : ℕ) : ways m 1 1 (-1) (fun _ => 0) = 16^m := by
  rw [factor]
  simp only [mixed_eq,prod_const,card_univ,Fintype.card_fin]

#print axioms factor
#print axioms better
#print axioms signed
#print axioms attained
end OddPower
