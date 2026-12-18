import Scalar
import Iid

/-!
The integer law is uniform on the image of all length-m digit words.
Independence gives the same probability to every ordered triple,
so counting integer hits gives the exact probabilities.
-/
namespace OddPower
open OddIid MeasureTheory Finset
open scoped ENNReal
noncomputable section

def q (m : ℕ) (_ : Dig m) : ℝ≥0∞ := 1 / (7^m)

theorem q_sum (m : ℕ) : (∑ i, q m i) = 1 := by
  simp only [q,Dig,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact ENNReal.mul_div_cancel (pow_ne_zero m (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

def mass (m : ℕ) : ℝ≥0∞ := 1 / (343^m)

theorem mass_ne (m : ℕ) : mass m ≠ 0 := by
  rw [mass,div_eq_mul_inv,one_mul]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))

theorem mass_fin (m : ℕ) : mass m ≠ ⊤ :=
  ENNReal.div_ne_top (by norm_num) (pow_ne_zero m (by norm_num))

theorem mass_triple (m : ℕ) (x y z : Dig m) : q m x * q m y * q m z = mass m := by
  simp only [q,mass,div_eq_mul_inv,one_mul]
  rw [← sq,← pow_succ,← ENNReal.inv_pow,← pow_mul,Nat.mul_comm m,pow_mul]
  norm_num

theorem measure_count (m : ℕ) (a b c t : ℤ) :
    μ (q m) {ω | a * X code 0 ω + b * X code 1 ω + c * X code 2 ω = t} =
      (count m a b c t : ℝ≥0∞) * mass m := by
  rw [event (q m) (q_sum m)]
  simp only [count,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  change (if a*code x+b*code y+c*code z=t then q m x*q m y*q m z else 0) = _
  split <;> simp_all [mass_triple]

theorem law_atom (m : ℕ) (i : Fin 3) (x : Dig m) :
    μ (q m) {ω | X code i ω = code x} = 1 / (7^m) := by
  have eq : (code (m:=m)) ⁻¹' {code x} = {x} := by
    ext y
    exact (code_injective m).eq_iff
  have law := congrArg (fun ν : Measure ℤ => ν {code x}) (marginal (q m) (q_sum m) code i)
  rw [Measure.map_apply (measurable_X code i) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable code) (measurableSet_singleton _),
      eq,base_atom] at law
  exact law

#print axioms q_sum
#print axioms mass_ne
#print axioms mass_fin
#print axioms mass_triple
#print axioms measure_count
#print axioms law_atom
end
end OddPower
