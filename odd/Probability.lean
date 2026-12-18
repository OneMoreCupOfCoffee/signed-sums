import Iid
import AllSigns

/-!
Probabilities of integer hits for the uniform law on the seven labels.
Every ordered triple contributes the same mass, including triples with
repeated labels.
-/
namespace OddProb
open OddIid OddCounts Finset
open scoped ENNReal
noncomputable section

def p (_ : Fin 7) : ℝ≥0∞ := 1/7

theorem p_sum : (∑ i, p i) = 1 := by
  simp only [p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat]
  exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

def unitMass : ℝ≥0∞ := 1/343

theorem triple_mass (x y z : Fin 7) : p x * p y * p z = unitMass := by
  simp only [p,unitMass,div_eq_mul_inv,one_mul]
  rw [← sq,← pow_succ,← ENNReal.inv_pow]
  norm_num

theorem event_eq (a b c t : ℤ) :
    μ p {ω | a * X label 0 ω + b * X label 1 ω + c * X label 2 ω = t} =
      (hits a b c t : ℝ≥0∞) * unitMass := by
  rw [event p p_sum]
  simp only [hits,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  change (if a*label x+b*label y+c*label z=t then p x*p y*p z else 0) = _
  split <;> simp_all [triple_mass]

theorem mass_eq (n : ℕ) : (n : ℝ≥0∞) * unitMass = n / 343 := by
  simp only [unitMass,div_eq_mul_inv,one_mul]

theorem gap : (16 : ℝ≥0∞) * unitMass < 17 * unitMass := by
  simp only [unitMass,div_eq_mul_inv,one_mul]
  exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)

#print axioms p_sum
#print axioms triple_mass
#print axioms event_eq
#print axioms mass_eq
#print axioms gap
end
end OddProb
