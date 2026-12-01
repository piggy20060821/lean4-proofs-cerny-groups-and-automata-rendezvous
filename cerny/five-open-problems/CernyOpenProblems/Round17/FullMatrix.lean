import CernyOpenProblems.Round17.QuasiSimple

namespace CernyOpenProblems.Round17.QuasiSimpleFamily

variable {m : ℕ}

def b : List Bool := [true]

def conjugate (m : ℕ) : List Bool :=
  (List.replicate m false ++ b) ++ List.replicate m false

theorem action_b (x : ZMod (2 * m)) :
    run (transition m) b x = if x = (m : ZMod (2 * m)) + 1 then m else 0 := by
  simp [b, run, transition]

theorem action_conjugate (x : ZMod (2 * m)) :
    run (transition m) (conjugate m) x = if x = 1 then 0 else m := by
  unfold conjugate
  rw [run_append, run_append, rotation, rotation, action_b]
  simp only [show x + (m : ZMod (2 * m)) = m + 1 ↔ x = 1 by
    rw [add_comm (m : ZMod (2 * m)) 1, add_left_inj]]
  split <;> simp [twice_half]

/-- Two words represent the same element of the quotient collapsing all reset maps. -/
def ReesEq (m : ℕ) (u v : List Bool) : Prop :=
  (∀ x, run (transition m) u x = run (transition m) v x) ∨
  (Reset (transition m) u ∧ Reset (transition m) v)

private abbrev opp (x y : ZMod (2 * m)) := (opposite m).r x y

private theorem two_vals_opp (x y : ZMod (2 * m)) (hx : x = 0 ∨ x = m)
    (hy : y = 0 ∨ y = m) : opp x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp)
  · exact Or.inr (twice_half m).symm
  · exact Or.inl rfl

private theorem b_outputs (x : ZMod (2 * m)) :
    run (transition m) b x = 0 ∨ run (transition m) b x = m := by
  rw [action_b]
  split
  · exact Or.inr rfl
  · exact Or.inl (by simp)

private theorem conjugate_outputs (x : ZMod (2 * m)) :
    run (transition m) (conjugate m) x = 0 ∨ run (transition m) (conjugate m) x = m := by
  rw [action_conjugate]
  split
  · exact Or.inl (by simp)
  · exact Or.inr rfl

private theorem suffixes_equal (half : (m : ZMod (2 * m)) ≠ 0) (u : List Bool)
    (narrow : ∀ x : ZMod (2 * m), opp (run (transition m) u 0) (run (transition m) u x)) :
    ReesEq m (u ++ b) (u ++ conjugate m) := by
  let anchor := run (transition m) u 0
  by_cases on : opp (1 : ZMod (2 * m)) anchor
  · left
    intro x
    rw [run_append, run_append, action_b, action_conjugate]
    have at_x := (opposite m).iseqv.trans on (narrow x)
    rcases at_x with hx | hx
    · rw [hx]
      simp
    · rw [hx, add_comm (1 : ZMod (2 * m)) m]
      have other : (m : ZMod (2 * m)) + 1 ≠ 1 := by
        intro eq
        apply half
        exact add_right_cancel (show (m : ZMod (2 * m)) + 1 = 0 + 1 by simpa using eq)
      simp [other]
  · right
    have away (x : ZMod (2 * m)) : ¬ opp (1 : ZMod (2 * m)) (run (transition m) u x) :=
      fun at_x => on ((opposite m).iseqv.trans at_x ((opposite m).iseqv.symm (narrow x)))
    have away₁ (x : ZMod (2 * m)) : run (transition m) u x ≠ 1 :=
      fun h => away x (Or.inl h.symm)
    have away₂ (x : ZMod (2 * m)) : run (transition m) u x ≠ m + 1 :=
      fun h => away x (Or.inr (h.trans (add_comm _ _)))
    constructor <;> intro x y <;>
      simp only [run_append, action_b, action_conjugate, away₁, away₂, ite_false]

private theorem b_prefix (w : List Bool) (x : ZMod (2 * m)) :
    opp (run (transition m) (b ++ w) 0) (run (transition m) (b ++ w) x) := by
  rw [run_append, run_append]
  exact stable_run (opposite_stable m) w (two_vals_opp _ _ (b_outputs 0) (b_outputs x))

private theorem c_prefix (w : List Bool) (x : ZMod (2 * m)) :
    opp (run (transition m) (conjugate m ++ w) 0)
      (run (transition m) (conjugate m ++ w) x) := by
  rw [run_append, run_append]
  exact stable_run (opposite_stable m) w (two_vals_opp _ _ (conjugate_outputs 0) (conjugate_outputs x))

theorem distinct_in_Rees (hm : 2 ≤ m) : ¬ ReesEq m b (conjugate m) := by
  let : NeZero (2 * m) := ⟨by omega⟩
  have half := half_nonzero m hm
  have e := exception_ne_zero m hm
  have one := one_ne_zero m hm
  rintro (eq | ⟨reset,_⟩)
  · exact half (by simpa [action_b, action_conjugate, Ne.symm e, Ne.symm one] using (eq 0).symm)
  · exact half (by simpa [action_b, Ne.symm e] using reset (m+1) 0)

/-- No faithful representation of the Rees quotient spans a full complex matrix algebra.
The hypotheses express the induced representation on words, including the zero class. -/
theorem no_faithful_full_matrix (hm : 2 ≤ m) (d : ℕ)
    (φ : List Bool → Matrix (Fin d) (Fin d) ℂ)
    (multiply : ∀ u v, φ (u ++ v) = φ u * φ v)
    (wellDefined : ∀ u v, ReesEq m u v → φ u = φ v)
    (faithful : ∀ u v, φ u = φ v → ReesEq m u v)
    (full : Submodule.span ℂ (Set.range φ) = ⊤) : False := by
  let : NeZero (2 * m) := ⟨by omega⟩
  have half := half_nonzero m hm
  let X := φ b - φ (conjugate m)
  have ne : X ≠ 0 := fun h => distinct_in_Rees hm (faithful _ _ (sub_eq_zero.mp h))
  have words (w : List Bool) : X * φ w * X = 0 := by
    have e₁ := wellDefined _ _ (suffixes_equal half (b ++ w) (b_prefix w))
    have e₂ := wellDefined _ _ (suffixes_equal half (conjugate m ++ w) (c_prefix w))
    simp only [multiply] at e₁ e₂
    dsimp [X]
    rw [sub_mul, sub_mul, mul_sub, mul_sub, e₁, e₂, sub_self, sub_self, sub_zero]
  have all (Y : Matrix (Fin d) (Fin d) ℂ) : X * Y * X = 0 := by
    have hY : Y ∈ Submodule.span ℂ (Set.range φ) := by simp [full]
    induction hY using Submodule.span_induction with
    | mem Y h =>
      obtain ⟨w,rfl⟩ := h
      exact words w
    | zero => simp
    | add y z _ _ hy hz => simp [mul_add,add_mul,hy,hz]
    | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc, hy, smul_zero]
  have someEntry : ∃ i j, X i j ≠ 0 := by
    by_contra! none
    exact ne (Matrix.ext none)
  obtain ⟨i,j,h⟩ := someEntry
  have entry := congrFun (congrFun (all (Matrix.single j i 1)) i) j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single j] at entry
  · rw [Matrix.single_mul_apply_same, one_mul] at entry
    exact (mul_ne_zero h h) entry
  · intro k _ hk
    rw [Matrix.single_mul_apply_of_ne (1 : ℂ) j i k j hk X, mul_zero]
  · simp

#print axioms no_faithful_full_matrix
end CernyOpenProblems.Round17.QuasiSimpleFamily
