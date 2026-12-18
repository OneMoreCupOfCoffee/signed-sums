import Counts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Base 256 keeps the signed values in [-90,90] distinct at each digit.
Linearity holds without any range restriction. Only decoding uses it.
-/
namespace OddPower
open Finset

def pack {m : ℕ} (v : Fin m → ℤ) : ℤ := ∑ i, (256 : ℤ)^i.val * v i

theorem pack_succ {m : ℕ} (v : Fin (m+1) → ℤ) :
    pack v = v 0 + 256 * pack (fun i : Fin m => v i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, pow_succ', mul_assoc, mul_sum]

theorem pack_inj {m : ℕ} {u v : Fin m → ℤ}
    (hu : ∀ i, -90 ≤ u i ∧ u i ≤ 90) (hv : ∀ i, -90 ≤ v i ∧ v i ≤ 90)
    (he : pack u = pack v) : u = v := by
  induction m with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ m ih =>
    rw [pack_succ, pack_succ v] at he
    have a := hu 0
    have b := hv 0
    have tail : pack (fun i : Fin m => u i.succ) =
        pack (fun i : Fin m => v i.succ) := by omega
    have rest := ih (fun i => hu i.succ) (fun i => hv i.succ) tail
    funext i
    exact Fin.cases (by omega : u 0 = v 0) (fun j => congrFun rest j) i

theorem pack_zero {m : ℕ} : pack (fun _ : Fin m => 0) = 0 := by
  simp [pack]

theorem pack_linear {m : ℕ} (a b c : ℤ) (x y z : Fin m → ℤ) :
    pack (fun i => a*x i + b*y i + c*z i) = a*pack x + b*pack y + c*pack z := by
  unfold pack
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

#print axioms pack_succ
#print axioms pack_inj
#print axioms pack_zero
#print axioms pack_linear
end OddPower
