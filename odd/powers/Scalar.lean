import Encode
import Product

namespace OddPower
open OddCounts Finset

def code {m : ℕ} (x : Dig m) : ℤ := pack (fun i => label (x i))

theorem code_injective (m : ℕ) : Function.Injective (code (m:=m)) := by
  intro x y he
  have ok (z : Dig m) (i : Fin m) : -90 ≤ label (z i) ∧ label (z i) ≤ 90 := by
    have := range_label (z i)
    omega
  have eq := pack_inj (ok x) (ok y) he
  exact funext fun i => injective_label (congrFun eq i)

def count (m : ℕ) (a b c t : ℤ) : ℕ :=
  ∑ x : Dig m, ∑ y : Dig m, ∑ z : Dig m,
    if a * code x + b * code y + c * code z = t then 1 else 0

def bounded (a b c : ℤ) : Prop :=
  ∀ x y z, -90 ≤ a * label x + b * label y + c * label z ∧
    a * label x + b * label y + c * label z ≤ 90

theorem signs_ok {a b c : ℤ} (ha : sign a) (hb : sign b) (hc : sign c) :
    bounded a b c := by
  intro x y z
  have := range_label x
  have := range_label y
  have := range_label z
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> omega

theorem unpack {m : ℕ} {a b c : ℤ} (h : bounded a b c)
    {v : Fin m → ℤ} (hv : ∀ i, -90 ≤ v i ∧ v i ≤ 90) :
    count m a b c (pack v) = ways m a b c v := by
  unfold count ways
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  have iff : a * code x + b * code y + c * code z = pack v ↔
      ∀ i, a * label (x i) + b * label (y i) + c * label (z i) = v i := by
    unfold code
    rw [← pack_linear]
    constructor
    · intro eq
      exact congrFun (pack_inj (fun i => h (x i) (y i) (z i)) hv eq)
    exact fun eq => congrArg pack (funext eq)
  simp only [iff]

theorem scalar_better (m : ℕ) : count m 1 1 (-2) 0 = 17^m := by
  have h : bounded 1 1 (-2) := by
    intro x y z
    have := range_label x
    have := range_label y
    have := range_label z
    omega
  have u := unpack (m:=m) h (v:=fun _ => 0) (by intro i; decide)
  rw [pack_zero,better] at u
  exact u

theorem scalar_attained (m : ℕ) : count m 1 1 (-1) 0 = 16^m := by
  have h : bounded 1 1 (-1) := signs_ok (.inl rfl) (.inl rfl) (.inr rfl)
  have u := unpack (m:=m) h (v:=fun _ => 0) (by intro i; decide)
  rw [pack_zero,attained] at u
  exact u

theorem scalar_signed (m : ℕ) {a b c : ℤ} (ha : sign a) (hb : sign b) (hc : sign c)
    (t : ℤ) : count m a b c t ≤ 16^m := by
  have h := signs_ok ha hb hc
  by_cases hex : ∃ x y z : Dig m, a * code x + b * code y + c * code z = t
  · obtain ⟨x,y,z,rfl⟩ := hex
    unfold code
    rw [← pack_linear,unpack h (fun i => h (x i) (y i) (z i))]
    exact signed m ha hb hc _
  push Not at hex
  simp [count,hex]

#print axioms code_injective
#print axioms signs_ok
#print axioms unpack
#print axioms scalar_better
#print axioms scalar_attained
#print axioms scalar_signed
end OddPower
