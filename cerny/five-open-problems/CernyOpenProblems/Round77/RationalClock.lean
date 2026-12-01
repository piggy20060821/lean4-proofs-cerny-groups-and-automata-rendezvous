import Mathlib

namespace Cerny77.RationalClock
abbrev E := QuadraticAlgebra ℚ (-1) 1

instance : Fact (∀ x : ℚ, x^2 ≠ -1+1*x) := ⟨by
  intro x h
  nlinarith [sq_nonneg (2*x-1)]⟩

noncomputable def ζ : E := ⟨0,1⟩

theorem eqn : ζ^2-ζ+1=0 := by
  change QuadraticAlgebra.omega ^ 2 - (QuadraticAlgebra.omega : E) + 1 = 0
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
  ext <;> norm_num [QuadraticAlgebra.omega]

theorem nz : ζ ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.im h; norm_num [ζ] at this
theorem no : ζ ≠ 1 := by
  intro h
  have he := congrArg QuadraticAlgebra.im h
  change (1 : ℚ) = 0 at he
  norm_num at he

theorem two : Module.finrank ℚ E = 2 := QuadraticAlgebra.finrank_eq_two _ _

-- In a rational basis, restriction of scalars sends these operations to
-- genuine rational matrices with exactly the same zero products.
section Encoding
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module E V]
  [Module ℚ V] [IsScalarTower ℚ E V]

noncomputable def encode (b : Module.Basis I ℚ V) (f : V →ₗ[E] V) :
    Matrix I I ℚ := LinearMap.toMatrix b b (f.restrictScalars ℚ)

theorem encode_comp (b : Module.Basis I ℚ V) (f g : V →ₗ[E] V) :
    encode b (f.comp g) = encode b f * encode b g := by
  unfold encode
  change LinearMap.toMatrix b b ((f.restrictScalars ℚ).comp (g.restrictScalars ℚ)) = _
  exact LinearMap.toMatrix_comp b b b _ _

theorem encode_zero_iff (b : Module.Basis I ℚ V) (f : V →ₗ[E] V) :
    encode b f = 0 ↔ f = 0 := by
  constructor
  · intro h; unfold encode at h
    have hf : f.restrictScalars ℚ = 0 := (LinearMap.toMatrix b b).map_eq_zero_iff.mp h
    ext x; exact DFunLike.congr_fun hf x
  · rintro rfl; simp [encode]

end Encoding

-- The excess ratio is unbounded; n is free even for two generators.
theorem no_quadratic_budget (c : ℕ) : ∃ m : ℕ, 2 ≤ m ∧
    c*(6*m)^2 < m*m*(m+1)+1 := by
  refine ⟨36*c+2,by omega,?_⟩
  ring_nf
  omega

#print axioms eqn
#print axioms encode_zero_iff
#print axioms encode_comp
#print axioms no_quadratic_budget
end Cerny77.RationalClock
