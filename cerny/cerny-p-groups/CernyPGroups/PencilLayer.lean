import Mathlib

namespace Cerny56.Pencil
open Polynomial
open scoped Polynomial BigOperators

private theorem surviving_coefficient (p z : ℚ[X]) (r : Nat)
    (low : ∀ i < r, z.coeff i = 0) :
    (p*z).coeff r = p.coeff 0 * z.coeff r := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_single (0,r)
  · intro ab hab hne
    have e : ab.1 + ab.2 = r := by simpa using hab
    have lt : ab.2 < r := by
      obtain ⟨a,b⟩ := ab
      change a + b = r at e
      change b < r
      by_contra! le
      exact hne (Prod.ext (by change a = 0; omega) (by change b = r; omega))
    simp [low ab.2 lt]
  · simp

/-- Genuine Cayley–Hamilton over ℚ[λ]. If all lower coefficients of the
observed powers vanish, the current layer is annihilated by *the constant
specialization* of the characteristic polynomial. No sign assumption on
any positive-order coefficient of the characteristic polynomial is used. -/
theorem pencil_layer {I : Type} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℚ[X]) (L : Matrix I I ℚ[X] →ₗ[ℚ[X]] ℚ[X]) (r : Nat)
    (lower : ∀ j ≤ Fintype.card I, ∀ i < r, (L (T^j)).coeff i = 0) :
    ∑ j ∈ Finset.range (Fintype.card I + 1),
      (T.map (Polynomial.constantCoeff : ℚ[X] →+* ℚ)).charpoly.coeff j * (L (T^j)).coeff r = 0 := by
  have ch := congrArg L T.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range,Matrix.charpoly_natDegree_eq_dim] at ch
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at ch
  have hc := congrArg (fun p : ℚ[X] => p.coeff r) ch
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hc
  rw [← hc]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.charpoly_map,Polynomial.coeff_map,surviving_coefficient _ _ _ (lower j (by simpa using hj))]
  rfl

/-- The positive annulus yields each layer separately under the one-sided
nonextension hypothesis. Charpoly normalization is checked at λ=0. -/
theorem annular_each {I : Type} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℚ[X]) (L : Matrix I I ℚ[X] →ₗ[ℚ[X]] ℚ[X]) (r t : Nat)
    (shape : ∀ j ≤ Fintype.card I,
      (T.map (Polynomial.constantCoeff : ℚ[X] →+* ℚ)).charpoly.coeff j = if t ≤ j then 1 else 0)
    (lower : ∀ j ≤ Fintype.card I, ∀ i < r, (L (T^j)).coeff i = 0)
    (sign : ∀ j ≤ Fintype.card I, (L (T^j)).coeff r ≤ 0)
    (j : Nat) (lo : t ≤ j) (hi : j ≤ Fintype.card I) : (L (T^j)).coeff r = 0 := by
  let weight := fun v => (T.map (Polynomial.constantCoeff : ℚ[X] →+* ℚ)).charpoly.coeff v
  have all_nonpos (v : Nat) (mem : v ∈ Finset.range (Fintype.card I+1)) :
      weight v * (L (T^v)).coeff r ≤ 0 := by
    have h : v ≤ Fintype.card I := by simpa using mem
    change _ * _ ≤ _
    dsimp only [weight]
    rw [shape v h]
    split <;> simp_all
  have z := (Finset.sum_eq_zero_iff_of_nonpos all_nonpos).mp (pencil_layer T L r lower) j (by simpa using hi)
  simpa [weight,shape j hi,lo] using z

#print axioms pencil_layer
#print axioms annular_each
end Cerny56.Pencil
