import Amplification
import Law

namespace OddPower
open OddCounts OddIid MeasureTheory
open scoped ENNReal

theorem growth (m : ℕ) : (m + 16) * 16^m ≤ 16 * 17^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      (m+1+16) * 16^(m+1) = ((m+1+16)*16) * 16^m := by ring
      _ ≤ ((m+16)*17) * 16^m := Nat.mul_le_mul_right _ (by omega)
      _ = ((m+16)*16^m) * 17 := by ring
      _ ≤ (16*17^m) * 17 := Nat.mul_le_mul_right _ ih
      _ = 16*17^(m+1) := by ring

theorem beats (C m : ℕ) (hm : 16*C < m+16) : C * 16^m < 17^m := by
  have h := Nat.mul_lt_mul_of_pos_right hm (by positivity : 0 < 16^m)
  rw [Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left (h.trans_le (growth m))

theorem powered_mass (n m : ℕ) :
    ((n^m : ℕ) : ℝ≥0∞) * mass m = (n : ℝ≥0∞)^m / (343^m) := by
  simp only [mass,Nat.cast_pow,div_eq_mul_inv,one_mul]

theorem mid (m : ℕ) :
    μ (q m) {ω | X code 0 ω + X code 1 ω - 2 * X code 2 ω = 0} = 17^m / (343^m) := by
  have h := measure_count m 1 1 (-2) 0
  rw [scalar_better,powered_mass] at h
  simpa only [one_mul,neg_mul,sub_eq_add_neg,Nat.cast_ofNat] using h

theorem best (m : ℕ) :
    μ (q m) {ω | X code 0 ω + X code 1 ω - X code 2 ω = 0} = 16^m / (343^m) := by
  have h := measure_count m 1 1 (-1) 0
  rw [scalar_attained,powered_mass] at h
  simpa only [neg_mul,one_mul,sub_eq_add_neg,Nat.cast_ofNat] using h

theorem ceiling (m : ℕ) (w : Fin 3 → ℤ) (hw : ∀ i, w i = 1 ∨ w i = -1) :
    (⨆ k : ℤ, μ (q m) {ω | (∑ i, w i * X code i ω) = k}) ≤ 16^m / (343^m) := by
  apply iSup_le
  intro k
  simp only [Fin.sum_univ_three]
  rw [measure_count]
  have h := scalar_signed m (hw 0) (hw 1) (hw 2) k
  have e := powered_mass 16 m
  rw [Nat.cast_ofNat] at e
  rw [← e]
  exact mul_le_mul_left (Nat.cast_le.mpr h) _

theorem unbounded : Amplification.separation := by
  intro C
  let m := 16*C+1
  refine ⟨m, μ (q m), X code, code, Nat.succ_pos _, probability _ (q_sum m),
    measurable_X code, independent _ (q_sum m) code, ident _ (q_sum m) code,
    code_injective m, fun _ _ => rfl, law_atom m, mid m, best m, ceiling m, ?_⟩
  rw [← mul_div_assoc]
  apply ENNReal.div_lt_div_right (pow_ne_zero m (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
  exact_mod_cast beats C m (by unfold m; omega)

#print axioms growth
#print axioms beats
#print axioms powered_mass
#print axioms mid
#print axioms best
#print axioms ceiling
#print axioms unbounded
end OddPower
