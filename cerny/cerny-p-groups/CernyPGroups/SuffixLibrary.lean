import CernyPGroups.OddCycleSpan
import CernyPGroups.RelativeCut

namespace Cerny57.SuffixLibrary
open OddCycle53 (act)
open LivePairs53 (run)
open Cerny57.RelativeCut (pull mass)
open scoped BigOperators

section Linear

variable {F I A V : Type*} [Field F] [AddCommGroup V] [Module F V]

def seedSpace (z : I → V) := Submodule.span F (Set.range z)

private def reach (M : A → V →ₗ[F] V) (z : I → V) (j : ℕ) : Submodule F V :=
  Submodule.span F {v | ∃ (i : I) (w : List A), w.length ≤ j ∧ act M (z i) w = v}

private theorem in_reach (M : A → V →ₗ[F] V) (z : I → V) (i : I) (w : List A)
    {j : Nat} (hw : w.length ≤ j) : act M (z i) w ∈ reach M z j :=
  Submodule.subset_span ⟨i,w,hw,rfl⟩

private theorem seed_le (M : A → V →ₗ[F] V) (z : I → V) :
    seedSpace (F:=F) z ≤ reach M z 0 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact in_reach M z i [] (Nat.zero_le _)

private theorem inc (M : A → V →ₗ[F] V) (z : I → V) {i j : Nat} (h : i ≤ j) :
    reach M z i ≤ reach M z j := by
  apply Submodule.span_mono
  rintro _ ⟨q,w,hw,rfl⟩
  exact ⟨q,w,hw.trans h,rfl⟩

private theorem closed_at_plateau (M : A → V →ₗ[F] V) (z : I → V) (j : Nat)
    (fixed : reach M z (j+1) = reach M z j) (i : I) (w : List A) :
    act M (z i) w ∈ reach M z j := by
  induction w with
  | nil => exact in_reach M z i [] (Nat.zero_le _)
  | cons a w ih =>
    have bank : reach M z j ≤ (reach M z (j+1)).comap (M a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,v,hv,rfl⟩
      exact in_reach M z p (a::v) (by simpa using hv)
    rw [←fixed]
    exact bank ih

/-- With all seeds available on day zero, the cost to a nonzero observation
is at most ambient dimension minus the rank of their *joint* initial span.
Both the word and the chosen seed in the conclusion are actual. -/
theorem short_joint_witness [FiniteDimensional F V] (M : A → V →ₗ[F] V) (z : I → V)
    (f : V →ₗ[F] F) (long : ∃ i w, f (act M (z i) w) ≠ 0) :
    ∃ (u : List A) (i : I), u.length ≤ Module.finrank F V - Module.finrank F (seedSpace (F:=F) z) ∧
      f (act M (z i) u) ≠ 0 := by
  classical
  let d := Module.finrank F (seedSpace (F:=F) z)
  let h := Module.finrank F V - d
  obtain ⟨i,w,hw⟩ := long
  by_contra! silent
  have inside : reach M z h ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,u,hu,rfl⟩
    exact silent u k hu
  have strict (j : Nat) (hj : j ≤ h) : reach M z j < reach M z (j+1) := by
    apply lt_of_le_of_ne (inc M z (Nat.le_succ j))
    intro eq
    exact hw (inside (inc M z hj (closed_at_plateau M z j eq.symm i w)))
  have growth (j : Nat) (hj : j ≤ h+1) : d+j ≤ Module.finrank F (reach M z j) := by
    induction j with
    | zero => simpa [d] using Submodule.finrank_mono (seed_le M z)
    | succ j ih =>
      have old := ih (by omega)
      have next := Submodule.finrank_lt_finrank_of_lt (strict j (by omega))
      omega
  have low := growth (h+1) le_rfl
  have top := Submodule.finrank_le (reach M z (h+1))
  dsimp [h] at low top
  omega

end Linear

section Signs

variable {I : Type*} [Fintype I]

theorem positive_readout (p g : I → ℝ) (hp : ∀ i, 0 < p i)
    (total : 0 ≤ ∑ i, p i * g i) (nz : ∃ i, g i ≠ 0) : ∃ i, 0 < g i := by
  by_contra! hn
  have sn (i : I) (_ : i ∈ Finset.univ) : p i * g i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp i).le (hn i)
  have eq := le_antisymm (Finset.sum_nonpos sn) total
  obtain ⟨i,hi⟩ := nz
  exact hi ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos sn).mp eq i (by simp))).resolve_left (hp i).ne')

end Signs

section Automaton

variable {Q A J : Type} [Fintype Q] [DecidableEq Q] [Fintype J]

private def pre (δ : A → Q → Q) (a : A) : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun x := x ∘ δ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def observe (R : Finset Q) : (Q → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ q ∈ R, x q
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' p x := by simp [Finset.mul_sum]

omit [Fintype Q] [DecidableEq Q] in
private theorem act_eval (δ : A → Q → Q) (v : Q → ℝ) (w : List A) (q : Q) :
    act (pre δ) v w q = v (run δ w q) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih _

/-- Center first, then take the common initial span of the actual terminal
columns. No centering parameter is changed after choosing a prefix. -/
noncomputable def column (δ : A → Q → Q) (S : Finset Q) (ρ : ℝ) (v : List A) (q : Q) : ℝ :=
  (if run δ v q ∈ S then 1 else 0) - ρ

private theorem evaluate (δ : A → Q → Q) (R S : Finset Q) (ρ : ℝ) (u v : List A) :
    observe R (act (pre δ) (column δ S ρ v) u) =
      (mass R (pull δ (u++v) S) : ℝ) - R.card*ρ := by
  classical
  change (∑ q ∈ R, act (pre δ) (column δ S ρ v) u q) = _
  simp only [act_eval,column,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have mask : R ∩ pull δ (u++v) S = R.filter (fun q => run δ v (run δ u q) ∈ S) := by
    ext q
    simp [Cerny57.RelativeCut.run_append]
  rw [mass,mask,Finset.card_filter]
  norm_cast

/-- A real suffix library with a coordinatewise nonnegative positive
mixture. A long strict gain implies a strict gain at a true prefix of
length at most |Q| minus the joint centered column rank. The suffix is
selected from the same library and paid at its actual length. -/
theorem short_library (δ : A → Q → Q) (R S : Finset Q) (ρ : ℝ)
    (v : J → List A) (h : Nat) (maxCost : ∀ j, (v j).length ≤ h)
    (p : J → ℝ) (positive : ∀ j, 0 < p j)
    (average : ∀ y, 0 ≤ ∑ j, p j * column δ S ρ (v j) y)
    (escapes : ∃ (u : List A) (j : J), (R.card : ℝ)*ρ < mass R (pull δ (u++v j) S)) :
    ∃ (u : List A) (j : J),
      u.length ≤ Fintype.card Q - Module.finrank ℝ (seedSpace (F:=ℝ) (fun k => column δ S ρ (v k))) ∧
      (u++v j).length ≤ h + (Fintype.card Q - Module.finrank ℝ (seedSpace (F:=ℝ) (fun k => column δ S ρ (v k)))) ∧
      (R.card : ℝ)*ρ < mass R (pull δ (u++v j) S) := by
  let z := fun j => column δ S ρ (v j)
  obtain ⟨long,k,more⟩ := escapes
  have escape : ∃ j w, observe R (act (pre δ) (z j) w) ≠ 0 := by
    refine ⟨k,long,?_⟩
    rw [evaluate]
    exact (sub_pos.mpr more).ne'
  obtain ⟨u,j,hl,nonzero⟩ := short_joint_witness (pre δ) z (observe R) escape
  have length : u.length ≤ Fintype.card Q - Module.finrank ℝ (seedSpace (F:=ℝ) z) := by simpa using hl
  let g := fun i => observe R (act (pre δ) (z i) u)
  have nonnegative : 0 ≤ ∑ i, p i * g i := by
    change 0 ≤ ∑ i, p i * ∑ y ∈ R, act (pre δ) (z i) u y
    simp only [act_eval,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg (fun y _ => average (run δ u y))
  obtain ⟨j',gain⟩ := positive_readout p g positive nonnegative ⟨j,nonzero⟩
  refine ⟨u,j',length,?_,?_⟩
  · have cap := maxCost j'
    rw [List.length_append]
    change _ ≤ h + (Fintype.card Q - Module.finrank ℝ (seedSpace (F:=ℝ) z))
    omega
  · change 0 < observe R (act (pre δ) (column δ S ρ (v j')) u) at gain
    rwa [evaluate,sub_pos] at gain

#print axioms short_joint_witness
#print axioms positive_readout
#print axioms short_library

end Automaton
end Cerny57.SuffixLibrary
