import CernyOpenProblems.Round17.Automata

namespace CernyOpenProblems.Round17.CircularPlane

inductive Letter | a | t | b deriving DecidableEq

def step : Letter → Fin 6 → Fin 6
  | .a, x => x + 1
  | .t, x => -x
  | .b, x => if x = 5 ∨ x = 0 ∨ x = 1 then 0 else 1

theorem full_cycle : ∀ x : Fin 6, ∃ k : Fin 6,
    run step (List.replicate k.val .a) 0 = x := by decide

theorem stronglyConnected : StronglyConnected step := by
  intro x y
  have h : ∀ x y : Fin 6, ∃ k : Fin 6, run step (List.replicate k.val .a) x = y := by
    decide
  obtain ⟨k, hk⟩ := h x y
  exact ⟨_, hk⟩

theorem resets : Reset step [.b, .b] := by
  change ∀ x y : Fin 6, run step [.b,.b] x = run step [.b,.b] y
  decide

theorem simple : Simple step := by
  intro s stable
  by_cases onlyEq : ∀ x y, s.r x y → x = y
  · exact Or.inl onlyEq
  · push Not at onlyEq
    obtain ⟨x, y, hxy, ne⟩ := onlyEq
    have witness : ∀ x y : Fin 6, x ≠ y → ∃ k : Fin 6,
        let w := List.replicate k.val Letter.a ++ [Letter.b]
        (run step w x = 0 ∧ run step w y = 1) ∨
          (run step w x = 1 ∧ run step w y = 0) := by decide
    obtain ⟨k, hk⟩ := witness x y ne
    have related := stable_run stable (List.replicate k.val Letter.a ++ [Letter.b]) hxy
    have base : s.r 0 1 := by
      rcases hk with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rw [hx, hy] at related
      · exact related
      · exact s.iseqv.symm related
    have next (i : Fin 6) : s.r i (i + 1) := by
      have hh : ∀ i : Fin 6, run step (List.replicate i.val Letter.a) 0 = i ∧
          run step (List.replicate i.val Letter.a) 1 = i + 1 := by decide
      have t := stable_run stable (List.replicate i.val Letter.a) base
      rwa [(hh i).1, (hh i).2] at t
    have all (i : Fin 6) : s.r 0 i := by
      fin_cases i
      · exact s.iseqv.refl 0
      · exact next 0
      · exact s.iseqv.trans (next 0) (next 1)
      · exact s.iseqv.trans (next 0) (s.iseqv.trans (next 1) (next 2))
      · exact s.iseqv.trans (next 0) (s.iseqv.trans (next 1)
          (s.iseqv.trans (next 2) (next 3)))
      · exact s.iseqv.trans (next 0) (s.iseqv.trans (next 1)
          (s.iseqv.trans (next 2) (s.iseqv.trans (next 3) (next 4))))
    exact Or.inr fun x y => s.iseqv.trans (s.iseqv.symm (all x)) (all y)

abbrev Vec := Fin 6 → ℂ

/-- The push-forward of state masses by one input letter. -/
def push (l : Letter) (x : Vec) (i : Fin 6) : ℂ :=
  ∑ j, if step l j = i then x j else 0

private theorem push_a (x : Vec) (i : Fin 6) : push .a x i = x (i - 1) := by
  have eq (j : Fin 6) : step .a j = i ↔ j = i - 1 := (eq_sub_iff_add_eq).symm
  simp [push, eq]

private theorem push_t (x : Vec) (i : Fin 6) : push .t x i = x (-i) := by
  have eq (j : Fin 6) : step .t j = i ↔ j = -i := neg_eq_iff_eq_neg
  simp [push, eq]

private theorem push_b (x : Vec) (i : Fin 6) :
    push .b x i = if i = 0 then x 0 + x 1 + x 5
      else if i = 1 then x 2 + x 3 + x 4 else 0 := by
  fin_cases i <;> simp [push, step, Fin.sum_univ_succ] <;> ring

private theorem sum6 (x : Vec) :
    ∑ i, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  simp [Fin.sum_univ_succ]
  ring

def V (x : Vec) : Prop := ∑ i, x i = 0

def W (x : Vec) : Prop :=
  x 0 = x 3 ∧ x 1 = x 4 ∧ x 2 = x 5 ∧ x 0 + x 1 + x 2 = 0

def plane : Submodule ℂ Vec where
  carrier := {x | W x}
  zero_mem' := by simp [W]
  add_mem' := by
    intro x y hx hy
    obtain ⟨hx₀,hx₁,hx₂,hxₛ⟩ := hx
    obtain ⟨hy₀,hy₁,hy₂,hyₛ⟩ := hy
    change W (x + y)
    refine ⟨by simp [hx₀,hy₀], by simp [hx₁,hy₁], by simp [hx₂,hy₂], ?_⟩
    change x 0 + y 0 + (x 1 + y 1) + (x 2 + y 2) = 0
    linear_combination hxₛ + hyₛ
  smul_mem' := by
    intro a x hx
    obtain ⟨h₀,h₁,h₂,hₛ⟩ := hx
    change W (a • x)
    refine ⟨by simp [h₀], by simp [h₁], by simp [h₂], ?_⟩
    change a * x 0 + a * x 1 + a * x 2 = 0
    linear_combination a * hₛ

theorem plane_in_augmentation {x : Vec} (hx : x ∈ plane) : V x := by
  obtain ⟨h₀,h₁,h₂,hₛ⟩ := hx
  unfold V
  rw [sum6]
  linear_combination 2*hₛ - h₀ - h₁ - h₂

theorem plane_invariant (l : Letter) {x : Vec} (hx : x ∈ plane) : push l x ∈ plane := by
  obtain ⟨h₀,h₁,h₂,hₛ⟩ := hx
  change W (push l x)
  cases l
  · simp only [W, push_a]
    change x 5 = x 2 ∧ x 0 = x 3 ∧ x 1 = x 4 ∧ x 5 + x 0 + x 1 = 0
    exact ⟨h₂.symm,h₀,h₁, by linear_combination hₛ - h₂⟩
  · simp only [W, push_t]
    change x 0 = x 3 ∧ x 5 = x 2 ∧ x 4 = x 1 ∧ x 0 + x 5 + x 4 = 0
    exact ⟨h₀,h₂.symm,h₁.symm, by linear_combination hₛ - h₂ - h₁⟩
  · simp [W, push_b]
    exact ⟨by linear_combination hₛ - h₂, by linear_combination hₛ - h₀ - h₁,
      by linear_combination 2*hₛ - h₀ - h₁ - h₂⟩

theorem plane_nontrivial : ∃ x ∈ plane, x ≠ (0 : Vec) := by
  let x : Vec := ![1,-1,0,1,-1,0]
  refine ⟨x, ?_, ?_⟩
  · change W x
    norm_num [W, x, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · intro eq
    have h := congrFun eq (0 : Fin 6)
    norm_num [x] at h

theorem plane_proper : ∃ x, V x ∧ x ∉ plane := by
  let x : Vec := ![1,-1,0,0,0,0]
  refine ⟨x, ?_, ?_⟩
  · simp [V, sum6, x, Matrix.cons_val_zero]
  · change ¬ W x
    norm_num [W, x, Matrix.cons_val_zero, Matrix.cons_val_succ]

/-- No nonzero zero-mass vector spans a line invariant under all three letters. -/
theorem no_invariant_line (x : Vec) (hx : V x) (hne : x ≠ 0) :
    ¬ ∀ l, ∃ c : ℂ, push l x = c • x := by
  intro bad
  obtain ⟨la, ha⟩ := bad .a
  obtain ⟨mu, ht⟩ := bad .t
  obtain ⟨nu, hb⟩ := bad .b
  have a0 := congrFun ha (0 : Fin 6)
  have a1 := congrFun ha (1 : Fin 6)
  have a2 := congrFun ha (2 : Fin 6)
  have a3 := congrFun ha (3 : Fin 6)
  have a4 := congrFun ha (4 : Fin 6)
  have a5 := congrFun ha (5 : Fin 6)
  simp only [push_a] at a0 a1 a2 a3 a4 a5
  change x 5 = la * x 0 at a0
  change x 0 = la * x 1 at a1
  change x 1 = la * x 2 at a2
  change x 2 = la * x 3 at a3
  change x 3 = la * x 4 at a4
  change x 4 = la * x 5 at a5
  have h0 : x 0 ≠ 0 := by
    intro eq
    apply hne
    have h₅ : x 5 = 0 := by rw [a0, eq, mul_zero]
    have h₄ : x 4 = 0 := by rw [a5, h₅, mul_zero]
    have h₃ : x 3 = 0 := by rw [a4, h₄, mul_zero]
    have h₂ : x 2 = 0 := by rw [a3, h₃, mul_zero]
    have h₁ : x 1 = 0 := by rw [a2, h₂, mul_zero]
    funext i
    fin_cases i <;> assumption
  have t0 := congrFun ht (0 : Fin 6)
  have t1 := congrFun ht (1 : Fin 6)
  simp only [push_t] at t0 t1
  change x 0 = mu * x 0 at t0
  change x 5 = mu * x 1 at t1
  have mu1 : mu = 1 := mul_right_cancel₀ h0 (by simpa using t0.symm)
  have same : x 5 = x 1 := by simpa [mu1] using t1
  have cancel : (la ^ 2 - 1) * x 0 = 0 := by
    have eq : la * (la * x 0) = x 0 := by rw [← a0, same, ← a1]
    linear_combination eq
  have squares : la ^ 2 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right h0)
  have signs : (la - 1) * (la + 1) = 0 := by linear_combination squares
  rcases mul_eq_zero.mp signs with pos | neg
  · have eq : la = 1 := sub_eq_zero.mp pos
    simp [eq] at a0 a1 a2 a3 a4 a5
    rw [V, sum6] at hx
    apply h0
    linear_combination (hx + 4*a1 + 3*a2 + 2*a3 + a4 - a0) / 6
  · have eq : la = -1 := eq_neg_of_add_eq_zero_left neg
    simp [eq] at a0 a1 a2 a3 a4 a5
    have x2 : x 2 = x 0 := by linear_combination a2 - a1
    have b2 := congrFun hb (2 : Fin 6)
    have b0 := congrFun hb (0 : Fin 6)
    norm_num [push_b] at b2 b0
    change x 0 + x 1 + x 5 = nu * x 0 at b0
    rw [x2] at b2
    have nz : nu = 0 := b2.resolve_right h0
    rw [nz, zero_mul] at b0
    apply h0
    linear_combination -b0 + a0 + a1

/-- Every invariant complex subspace inside the augmentation space has
dimension different from one, while `plane` is nonzero and proper there. -/
theorem no_one_dimensional_submodule (U : Submodule ℂ Vec)
    (inside : ∀ x ∈ U, V x)
    (invariant : ∀ l x, x ∈ U → push l x ∈ U) : Module.finrank ℂ U ≠ 1 := by
  intro dim
  obtain ⟨v, hv, basis⟩ := (finrank_eq_one_iff' (K := ℂ) (V := U)).mp dim
  have hv' : (v : Vec) ≠ 0 := fun h => hv (Subtype.ext h)
  apply no_invariant_line v (inside v v.property) hv'
  intro l
  obtain ⟨c, hc⟩ := basis ⟨push l v, invariant l v v.property⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

#print axioms full_cycle
#print axioms simple
#print axioms plane_invariant
#print axioms plane_nontrivial
#print axioms plane_proper
#print axioms no_one_dimensional_submodule
end CernyOpenProblems.Round17.CircularPlane
