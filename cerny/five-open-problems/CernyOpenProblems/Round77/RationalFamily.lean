import CernyOpenProblems.Round77.ClockFinite
import CernyOpenProblems.Round77.RationalClock

namespace Cerny77.RationalFamily
open ClockCost ClockFinite RationalClock

def evalMat {d : ℕ} (a h : Matrix (Fin d) (Fin d) ℚ) :
    List Letter → Matrix (Fin d) (Fin d) ℚ
  | [] => 1
  | .A :: w => evalMat a h w * a
  | .H :: w => evalMat a h w * h

section Encoding
variable {V : Type*} [AddCommGroup V] [Module E V] [Module ℚ V] [IsScalarTower ℚ E V]
    {d : ℕ}
theorem encode_eval (b : Module.Basis (Fin d) ℚ V) (a h : Module.End E V) (w : List Letter) :
    encode b (evalLinear a h w) = evalMat (encode b a) (encode b h) w := by
  induction w with
  | nil =>
    change LinearMap.toMatrix b b (LinearMap.id : V →ₗ[ℚ] V) = 1
    simp
  | cons j w ih =>
    cases j <;> simp only [evalLinear,evalMat] <;>
      rw [←ih] <;> apply encode_comp

theorem encode_read_zero (b : Module.Basis (Fin d) ℚ V) (a h : Module.End E V) (w : List Letter) :
    evalMat (encode b a) (encode b h) w = 0 ↔ ∀ x, read a h w x = 0 := by
  rw [←encode_eval,encode_zero_iff]
  constructor
  · intro hf x
    rw [←evalLinear_apply,hf]
    rfl
  · intro hx
    exact LinearMap.ext (fun x => (evalLinear_apply a h w x).trans (hx x))

theorem encode_read_finite (b : Module.Basis (Fin d) ℚ V) (a h : Module.End E V)
    (hf : (Set.range (read a h)).Finite) :
    (Set.range (evalMat (encode b a) (encode b h))).Finite := by
  have hs : (Set.range (evalLinear a h)).Finite := by
    apply Set.Finite.of_finite_image (f := fun f : Module.End E V => (f : V → V)) _ DFunLike.coe_injective.injOn
    apply hf.subset
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,(funext (evalLinear_apply a h w)).symm⟩
  apply (hs.image (encode b)).subset
  rintro _ ⟨w,rfl⟩
  exact ⟨_,⟨w,rfl⟩,encode_eval b a h w⟩
end Encoding

/-- Concrete rational square matrices, finite word monoid, and exact mortality threshold. -/
theorem rational_family (p q r : ℕ) (hp : 1<p) (hq : 1<q) (hc : p.Coprime q) :
    ∃ a h : Matrix (Fin (2*(p+q+r))) (Fin (2*(p+q+r))) ℚ,
      (Set.range (evalMat a h)).Finite ∧
      (∀ w, evalMat a h w = 0 → (r+1)*(p*q)+1 ≤ w.length) ∧
       ∃ w, evalMat a h w = 0 ∧ w.length = (r+1)*(p*q)+1 := by
  classical
  let _ : NeZero p := ⟨by omega⟩
  let _ : NeZero q := ⟨by omega⟩
  let V := ConcreteClock.V E p q r
  have dim : Module.finrank ℚ V = 2*(p+q+r) := by
    rw [←Module.finrank_mul_finrank ℚ E V, RationalClock.two, ConcreteClock.dimension]
  let b := Module.finBasisOfFinrankEq ℚ V dim
  let a : Module.End E V := (ConcreteClock.A E p q r).toLinearMap
  let h : Module.End E V := ConcreteClock.H p q r ζ
  refine ⟨encode b a, encode b h, encode_read_finite b a h
    (concrete_finite p q r ζ eqn), ?_, ?_⟩
  obtain ⟨lower, w, kill, len⟩ := ConcreteClock.exact_threshold p q r ζ hp hq hc nz no
  · exact fun w hw => lower w ((encode_read_zero b a h w).mp hw)
  · obtain ⟨_,w,kill,len⟩ := ConcreteClock.exact_threshold p q r ζ hp hq hc nz no
    exact ⟨w,(encode_read_zero b a h w).mpr kill,len⟩

theorem unbounded (budget cutoff : ℕ) :
    ∃ d : ℕ, cutoff < d ∧ ∃ a h : Matrix (Fin d) (Fin d) ℚ,
      (Set.range (evalMat a h)).Finite ∧ (∃ w, evalMat a h w = 0) ∧
      ∀ w, evalMat a h w = 0 → budget*d^2 < w.length := by
  let m := 36*budget + cutoff + 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hex : budget*(6*m)^2 < m*m*(m+1)+1 := by
    have hc : 36*budget ≤ m := by dsimp [m]; omega
    have hv := Nat.mul_le_mul_right (m*m) hc
    nlinarith only [hv, Nat.zero_le (m*m)]
  have size : cutoff < 2*(m+(m+1)+(m-1)) := by dsimp [m]; omega
  have cop : m.Coprime (m+1) := by simp
  obtain ⟨a,h,hf,hl,w,hw,_⟩ := rational_family m (m+1) (m-1) (by omega) (by omega) cop
  refine ⟨_, size, a,h,hf, ⟨w,hw⟩, ?_⟩
  intro v hv
  have hl' := hl v hv
  have hdim : 2*(m+(m+1)+(m-1)) = 6*m := by omega
  have hr : m-1+1=m := by omega
  rw [hr] at hl'
  rw [hdim]
  rw [Nat.mul_assoc] at hex
  exact hex.trans_le hl'

#print axioms unbounded
#print axioms rational_family
end Cerny77.RationalFamily
