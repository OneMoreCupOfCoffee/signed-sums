import Question
import Probability

namespace Review
open MeasureTheory ProbabilityTheory OddProb OddCounts OddIid
open scoped ENNReal
noncomputable section

def coeff : Fin 3 → ℝ := ![1,1,-2]

theorem larger :
    μ p {ω | (∑ i, coeff i * (X label i ω : ℝ)) = 0} = 17 * unitMass := by
  have same : {ω | (∑ i, coeff i * (X label i ω : ℝ)) = 0} =
      {ω | 1*X label 0 ω + 1*X label 1 ω + (-2)*X label 2 ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Fin.sum_univ_three]
    change (1:ℝ) * ↑(X label 0 ω) + 1 * ↑(X label 1 ω) + (-2) * ↑(X label 2 ω) = 0 ↔ _
    norm_cast
  rw [same,event_eq,improved]
  norm_num

theorem ceiling (w : Fin 3 → ℤ) (hw : ∀ i, w i = 1 ∨ w i = -1) :
    (⨆ k : ℤ, μ p {ω | (∑ i, w i * X label i ω) = k}) ≤ 16 * unitMass := by
  apply iSup_le
  intro k
  simp only [Fin.sum_univ_three]
  rw [event_eq]
  refine mul_le_mul_left ?_ _
  exact_mod_cast all_signed (hw 0) (hw 1) (hw 2) k

theorem certified : ¬ question := by
  intro h
  let _ := probability p p_sum
  obtain ⟨w,hw,dom⟩ := h _ (μ p) (X label) (measurable_X label)
    (independent p p_sum label) (ident p p_sum label)
  have nz : ∀ i, coeff i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [coeff]
  have falseBound := (dom coeff nz 0).trans (ceiling w hw)
  rw [larger] at falseBound
  exact (not_le_of_gt gap) falseBound

end
end Review

#print axioms Review.certified
