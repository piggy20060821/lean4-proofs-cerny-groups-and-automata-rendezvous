import CernyPGroups.CycleRank
import Mathlib

/-! Principal minors of the genuine transition matrix of a one-cluster transformation. -/

namespace Cerny64.FunctionalCharpoly

open Cerny63.CycleRank Polynomial
variable {Q : Type} [DecidableEq Q]

private abbrev minor (f : Q → Q) (s : Finset Q) : ℚ :=
  ((table ℚ f).submatrix (Subtype.val : s → Q) Subtype.val).det

private theorem invariant_of_nonzero (f : Q → Q) (s : Finset Q) (hs : minor f s ≠ 0) :
    s.image f = s := by
  classical
  suffices h : s ⊆ s.image f from Finset.eq_of_subset_of_card_le h Finset.card_image_le |>.symm
  intro y hy
  by_contra h
  apply hs
  apply Matrix.det_eq_zero_of_column_eq_zero (⟨y,hy⟩ : s)
  intro x
  have hne : f x.val ≠ y := fun he ↦ h (Finset.mem_image.mpr ⟨x,x.property,he⟩)
  simp [Matrix.submatrix_apply,table,hne]

private theorem subset_eq_cycle (f : Q → Q) {m l : ℕ} (c : Fin m ↪ Q)
    (step : ∀ i, f (c i) = c (finRotate m i))
    (enter : ∀ x, ∃ i, f^[l] x = c i)
    (s : Finset Q) (ne : s.Nonempty) (h : s.image f = s) :
    s = Finset.univ.map c := by
  classical
  have hit (k : ℕ) : s.image (f^[k]) = s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', ← Finset.image_image, ih, h]
  have sub : s ⊆ Finset.univ.map c := by
    intro x hx
    rw [← hit l] at hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi⟩ := enter y
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi.symm⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (sub hx)
  have : NeZero m := i.neZero
  have comm : Function.Semiconj c (finRotate m) f := fun j ↦ (step j).symm
  apply Finset.Subset.antisymm sub
  intro y hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
  have hr : (finRotate m)^[(j-i).val] i = j := by
    rw [← finCycle_eq_finRotate_iterate]
    simp [finCycle_apply]
  rw [← hr, comm.iterate_right]
  rw [← hit (j-i).val]
  exact Finset.mem_image.mpr ⟨c i,hi ▸ hx,rfl⟩

private theorem cycle_minor (f : Q → Q) {m : ℕ} (c : Fin m ↪ Q)
    (step : ∀ i, f (c i) = c (finRotate m i)) :
    minor f (Finset.univ.map c) = (-1)^(m-1) := by
  classical
  let e : Fin m ≃ ↥(Finset.univ.map c) :=
    Equiv.ofBijective (fun i ↦ ⟨c i, Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
      ⟨fun _ _ h ↦ c.injective (congrArg Subtype.val h), by
        rintro ⟨x,hx⟩
        obtain ⟨i, _,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨i,rfl⟩⟩
  unfold minor
  rw [← Matrix.det_submatrix_equiv_self e]
  have matrix_eq : (((table ℚ f).submatrix (Subtype.val : (Finset.univ.map c) → Q) Subtype.val
      ).submatrix e e) = (finRotate m).permMatrix ℚ := by
    ext i j
    change (if f (c i) = c j then (1 : ℚ) else 0) = _
    rw [step]
    simp [Equiv.Perm.permMatrix, eq_comm]
  rw [matrix_eq, Matrix.det_permutation, sign_finRotate]
  simp

variable [Fintype Q]

/-- A genuine labelled cycle and uniform eventual entrance into it determine the full matrix. -/
theorem one_cluster (f : Q → Q) {m l : ℕ} (hm : 0 < m) (c : Fin m ↪ Q)
    (step : ∀ i, f (c i) = c (finRotate m i)) (enter : ∀ x, ∃ i, f^[l] x = c i) :
    (table ℚ f).charpoly = X ^ (Fintype.card Q - m) * (X ^ m - 1) := by
  classical
  let n := Fintype.card Q
  let C := Finset.univ.map c
  have hc : C.card = m := by simp [C]
  have hmn : m ≤ n := by simpa [n] using Fintype.card_le_of_injective c c.injective
  have lhs (q : ℕ) (hq : q ≤ n) :=
    Matrix.charpoly_coeff_eq_sum_minors (table ℚ f) (n-q) (by omega)
  have rhs : (X : ℚ[X]) ^ (n-m) * (X^m-1) = X^n - X^(n-m) := by
    rw [mul_sub,mul_one,←pow_add,Nat.sub_add_cancel hmn]
  change _ = (X : ℚ[X]) ^ (n-m) * (X^m-1)
  rw [rhs]
  ext q
  by_cases hq : q ≤ n
  · have hq' := lhs q hq
    change (table ℚ f).charpoly.coeff (n - (n-q)) = _ at hq'
    rw [show n-(n-q)=q by omega] at hq'
    rw [hq', coeff_sub, coeff_X_pow, coeff_X_pow]
    by_cases htop : q=n
    · subst q
      simp [show n ≠ n-m by omega]
    by_cases hcyc : q=n-m
    · have hk : n-q=m := by omega
      rw [hk]
      have only : (∑ s ∈ Finset.univ.powersetCard m, minor f s) = minor f C := by
        apply Finset.sum_eq_single C
        · intro s hs hsC
          by_contra bad
          have card : s.card=m := (Finset.mem_powersetCard.mp hs).2
          exact hsC (subset_eq_cycle f c step enter s (Finset.card_pos.mp (by omega))
            (invariant_of_nonzero f s bad))
        · intro h
          exact False.elim (h (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩))
      change (-1 : ℚ)^m * (∑ s ∈ Finset.univ.powersetCard m, minor f s) = _
      rw [only, cycle_minor f c step]
      have hneg : (-1 : ℚ)^m * (-1)^(m-1) = -1 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
        simp only [Nat.succ_sub_one, pow_succ]
        have hsq : ((-1 : ℚ)^k)^2=1 := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
        nlinarith
      rw [ite_eq_right htop, ite_eq_left hcyc, zero_sub]
      exact hneg
    · have vanish : (∑ s ∈ Finset.univ.powersetCard (n-q), minor f s) = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        by_contra bad
        have card := (Finset.mem_powersetCard.mp hs).2
        have eq := subset_eq_cycle f c step enter s (Finset.card_pos.mp (by omega))
          (invariant_of_nonzero f s bad)
        have sc : s.card=m := by simp [eq]
        omega
      change (-1 : ℚ)^(n-q) * (∑ s ∈ Finset.univ.powersetCard (n-q), minor f s) = _
      simp [vanish,htop,hcyc]
  · have hl : (table ℚ f).charpoly.coeff q = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [Matrix.charpoly_natDegree_eq_dim]
      omega
    rw [hl,coeff_sub,coeff_X_pow,coeff_X_pow]
    simp [show q ≠ n by omega,show q ≠ n-m by omega]

#print axioms one_cluster

end Cerny64.FunctionalCharpoly
