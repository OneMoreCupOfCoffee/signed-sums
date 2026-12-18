import Counts
namespace OddCounts

set_option maxHeartbeats 2500000 in
theorem plus_table : ∀ j : Fin 91, quick 1 (j.val : ℤ) ≤ 15 := by
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem mixed_table : ∀ j : Fin 91, quick (-1) ((j.val : ℤ) - 30) ≤ 16 := by
  decide +kernel

theorem plus_bound (t : ℤ) : hits 1 1 1 t ≤ 15 := by
  by_cases h : 0 ≤ t ∧ t ≤ 90
  · rw [quick_hits]
    have e := plus_table ⟨t.toNat,by omega⟩
    simpa only [Int.toNat_of_nonneg h.1] using e
  have no (x y z : Fin 7) : ¬ 1*label x+1*label y+1*label z = t := by
    have := range_label x
    have := range_label y
    have := range_label z
    omega
  simp only [hits, no, ite_false,Finset.sum_const_zero]
  omega

theorem mixed_bound (t : ℤ) : hits 1 1 (-1) t ≤ 16 := by
  by_cases h : -30 ≤ t ∧ t ≤ 60
  · rw [quick_hits]
    have e := mixed_table ⟨(t+30).toNat,by omega⟩
    simpa only [Int.toNat_of_nonneg (show 0 ≤ t+30 by omega),add_sub_cancel_right] using e
  have no (x y z : Fin 7) : ¬ 1*label x+1*label y+(-1)*label z = t := by
    have := range_label x
    have := range_label y
    have := range_label z
    omega
  simp only [hits, no, ite_false,Finset.sum_const_zero]
  omega

#print axioms plus_table
#print axioms mixed_table
#print axioms plus_bound
#print axioms mixed_bound
end OddCounts
