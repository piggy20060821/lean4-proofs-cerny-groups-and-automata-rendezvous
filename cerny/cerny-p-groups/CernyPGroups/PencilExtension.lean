import CernyPGroups.PencilDescent
import CernyPGroups.OddCycleSpan

namespace Cerny56.Pencil
open Matrix Polynomial
open scoped BigOperators Polynomial
variable {K I : Type} [DecidableEq K] [Fintype K] [Fintype I] [DecidableEq I]

private def readout {R : Type} [CommSemiring R] (x y : I → R) : Matrix I I R →ₗ[R] R where
  toFun N := x ⬝ᵥ (N *ᵥ y)
  map_add' _ _ := by rw [add_mulVec,dotProduct_add]
  map_smul' s N := by simp [smul_mulVec]

omit [DecidableEq I] in
private theorem readout_constant (x y : I → ℚ) (P : Matrix I I ℚ) :
    readout (C ∘ x) (C ∘ y) (P.map C) = C (x ⬝ᵥ (P *ᵥ y)) := by
  simp [readout,dotProduct,mulVec,map_sum,Matrix.map_apply]

omit [Fintype I] [DecidableEq I] in

private theorem at_zero (M : K → Matrix I I ℚ) (a : K) :
    (letterPencil M (price a)).map (Polynomial.constantCoeff : ℚ[X] →+* ℚ) = M a := by
  classical
  ext i j
  simp only [letterPencil,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul]
  rw [Finset.sum_eq_single a]
  · simp [price]
  · intro b _ h
    simp [price,h]
  · simp

omit [DecidableEq K] [Fintype K] in
private theorem act_prod (M : K → Matrix I I ℚ) (x : I → ℚ) (u : List K) :
    OddCycle53.act (fun b => (M b).mulVecLin) x u = (u.map M).prod *ᵥ x := by
  induction u with
  | nil => simp [OddCycle53.act]
  | cons b v ih => simp [OddCycle53.act,ih,mulVec_mulVec]

/-- Abstract finite, real-word relative extension. F is an observation;
its change at the left letter b is represented by a fixed row x_b and
an orbit column y in dimension d. Long extension implies extension
within d+1 real letters, under a one-cluster-shaped positive characteristic
polynomial, left stationarity and right period. -/
theorem short_extension (M : K → Matrix I I ℚ) (a : K) (x : K → I → ℚ) (y : I → ℚ)
    (F : List K → ℚ)
    (realize : ∀ b u, x b ⬝ᵥ ((u.map M).prod *ᵥ y) = F (b::u) - F u)
    (t m : Nat) (hm : 0 < m) (width : Fintype.card I+1=t+m)
    (shape : ∀ j ≤ Fintype.card I, (M a).charpoly.coeff j = if t ≤ j then 1 else 0)
    (left : ∀ u, F (a::u) = F u)
    (periodic : ∀ u, F (u ++ List.replicate m a) = F u)
    (escape : ∃ w, F [] < F w) : ∃ w, w.length ≤ Fintype.card I + 1 ∧ F [] < F w := by
  classical
  by_contra failed
  push Not at failed
  let L (b : K) := readout (C ∘ x b) (C ∘ y)
  have initial (b : K) (u : List K) : L b ((u.map M).prod.map C) = C (F (b::u) - F u) := by
    rw [←realize b u]
    exact readout_constant _ _ _
  have short := pencil_nonextension M a L F initial t m hm width (by simpa only [at_zero] using shape)
    left periodic failed
  have all (b : K) (u : List K) : F (b::u) = F u := by
    by_contra neq
    have nz : x b ⬝ᵥ ((u.map M).prod *ᵥ y) ≠ 0 := by rw [realize]; exact sub_ne_zero.mpr neq
    by_cases hy : y = 0
    · simp [hy] at nz
    · let obs := dotProductEquiv ℚ I (x b)
      have detected : obs (OddCycle53.act (fun k => (M k).mulVecLin) y u) ≠ 0 := by
        rw [act_prod]
        exact nz
      obtain ⟨w,hl,hw⟩ := OddCycle53.short_witness (fun k => (M k).mulVecLin) y hy
        (Fintype.card I) (by simp) obs u detected
      rw [act_prod] at hw
      change x b ⬝ᵥ ((w.map M).prod *ᵥ y) ≠ 0 at hw
      exact hw (by rw [realize,short b w hl,sub_self])
  obtain ⟨w,hw⟩ := escape
  have eq (u : List K) : F u = F [] := by
    induction u with
    | nil => rfl
    | cons b v ih => exact (all b v).trans ih
  exact hw.ne' (eq w)

#print axioms short_extension
end Cerny56.Pencil
