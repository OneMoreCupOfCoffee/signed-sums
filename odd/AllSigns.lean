import TargetBounds

namespace OddCounts
open Finset

def sign (a : ℤ) : Prop := a = 1 ∨ a = -1

theorem swap12 (a b c t : ℤ) : hits a b c t = hits b a c t := by
  unfold hits
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [add_comm (a * label y) (b * label x)]

theorem swap23 (a b c t : ℤ) : hits a b c t = hits a c b t := by
  unfold hits
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  rw [add_right_comm (a * label x) (b * label z) (c * label y)]

theorem flip (a b c t : ℤ) : hits (-a) (-b) (-c) t = hits a b c (-t) := by
  unfold hits
  have eq (x y z : Fin 7) :
      -a*label x + -b*label y + -c*label z = t ↔ a*label x + b*label y + c*label z = -t := by
    simp only [neg_mul]
    omega
  simp only [eq]

theorem all_signed {a b c : ℤ} (ha : sign a) (hb : sign b) (hc : sign c) (t : ℤ) :
    hits a b c t ≤ 16 := by
  have h (u : ℤ) : hits 1 1 1 u ≤ 16 := (plus_bound u).trans (by decide)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  · exact h t
  · exact mixed_bound t
  · rw [swap23]; exact mixed_bound t
  · rw [swap12, swap23]
    simpa only [neg_neg] using (flip 1 1 (-1) t).le.trans (mixed_bound (-t))
  · rw [swap12, swap23]; exact mixed_bound t
  · rw [swap23]
    simpa only [neg_neg] using (flip 1 1 (-1) t).le.trans (mixed_bound (-t))
  · simpa only [neg_neg] using (flip 1 1 (-1) t).le.trans (mixed_bound (-t))
  exact (flip 1 1 1 t).le.trans (h (-t))

theorem strict {a b c : ℤ} (ha : sign a) (hb : sign b) (hc : sign c) (t : ℤ) :
    hits a b c t < hits 1 1 (-2) 0 := by
  rw [improved]
  exact lt_of_le_of_lt (all_signed ha hb hc t) (by decide)

#print axioms swap12
#print axioms swap23
#print axioms flip
#print axioms all_signed
#print axioms strict
end OddCounts
