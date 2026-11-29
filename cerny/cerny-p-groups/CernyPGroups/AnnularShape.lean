import Mathlib

namespace Cerny64.AnnularShape
open Polynomial Finset
open scoped BigOperators Polynomial

theorem coeff_window (p : ℚ[X]) (t m : ℕ)
    (h : p * (X-1) = X^t * (X^m-1)) {j : ℕ} (hj : j<t+m) :
    p.coeff j = if t≤j then 1 else 0 := by
  have nz : (X-1 : ℚ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℚ)
  have eq : p = X^t * ∑ i ∈ range m, X^i := by
    apply mul_right_cancel₀ nz
    rw [mul_assoc,geom_sum_mul,h]
  rw [eq,coeff_X_pow_mul']
  split_ifs with ht
  · have mem : j-t ∈ range m := mem_range.mpr (by omega)
    simp [coeff_X_pow,mem,eq_comm]
  · rfl

end Cerny64.AnnularShape
#print axioms Cerny64.AnnularShape.coeff_window
