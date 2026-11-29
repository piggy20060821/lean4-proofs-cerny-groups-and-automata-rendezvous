import CernyPGroups.SuffixLibrary

namespace Cerny57.Redistribution
open LivePairs53 (run)
open OddCycle53 (act)
open Cerny57.SuffixLibrary (seedSpace short_joint_witness positive_readout)
open scoped BigOperators

section Rank
variable {Q J : Type} [Fintype J] [DecidableEq J]

noncomputable def centered (f : Q → J) (μ : J → ℝ) (j : J) (q : Q) : ℝ :=
  (if f q = j then 1 else 0) - μ j

private noncomputable def combination (f : Q → J) (μ : J → ℝ) : (J → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun a q := a (f q) - ∑ j, a j * μ j
  map_add' a b := by
    ext q
    simp [add_mul,Finset.sum_add_distrib]
    ring
  map_smul' s a := by
    ext q
    simp [mul_assoc,←Finset.mul_sum,mul_sub]

private theorem range_combination (f : Q → J) (μ : J → ℝ) :
    LinearMap.range (combination f μ) = seedSpace (F:=ℝ) (centered f μ) := by
  classical
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    have as_sum : combination f μ a = ∑ j, a j • centered f μ j := by
      ext q
      simp [combination,centered,Finset.sum_apply,mul_sub,Finset.sum_sub_distrib,mul_ite]
    rw [as_sum]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨fun i => if i=j then 1 else 0,?_⟩
    ext q
    simp [combination,centered,ite_mul]

/-- The r indicators of nonempty fibers with individual centerings summing
to one span exactly dimension r-1. Surjectivity is essential. -/
theorem centered_fiber_rank [Nonempty J] (f : Q → J) (onto : Function.Surjective f)
    (μ : J → ℝ) (unit : ∑ j, μ j = 1) :
    Module.finrank ℝ (seedSpace (F:=ℝ) (centered f μ))+1 = Fintype.card J := by
  classical
  have ker : LinearMap.ker (combination f μ) = Submodule.span ℝ {(1 : J → ℝ)} := by
    apply le_antisymm
    · intro x hx
      apply Submodule.mem_span_singleton.mpr
      refine ⟨∑ j, x j * μ j,?_⟩
      funext j
      obtain ⟨q,rfl⟩ := onto j
      have v := congrFun (LinearMap.mem_ker.mp hx) q
      change x (f q) - ∑ j, x j * μ j = 0 at v
      simpa using (sub_eq_zero.mp v).symm
    · apply Submodule.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      apply LinearMap.mem_ker.mpr
      ext q
      simp [combination,unit]
  have h := (combination f μ).finrank_range_add_finrank_ker
  rw [ker,finrank_span_singleton (by exact one_ne_zero : (1 : J → ℝ) ≠ 0),range_combination] at h
  simpa using h
end Rank

section Dynamics
variable {Q A J : Type} [Fintype Q] [DecidableEq Q] [Fintype J] [DecidableEq J]

/-- Number of actual R-starts in a given terminal fiber, with multiplicities. -/
def count (R : Finset Q) (f : Q → J) (i : J) := (R.filter fun q => f q = i).card

omit [Fintype Q] [DecidableEq Q] in
private theorem count_total (R : Finset Q) (f : Q → J) : (∑ j, count R f j) = R.card := by
  classical
  simp only [count,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private def pre (δ : A → Q → Q) (a : A) : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun x := x ∘ δ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def obs (R : Finset Q) : (Q → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ q ∈ R, x q
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' p x := by simp [Finset.mul_sum]

omit [Fintype Q] [DecidableEq Q] in
private theorem action_eval (δ : A → Q → Q) (v : Q → ℝ) (w : List A) (q : Q) :
    act (pre δ) v w q = v (run δ w q) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih _

omit [Fintype Q] [DecidableEq Q] [Fintype J] in
private theorem observed (δ : A → Q → Q) (f : Q → J) (R : Finset Q) (i : J)
    (rpos : (R.card : ℝ) ≠ 0) (w : List A) :
    obs R (act (pre δ) (centered f (fun j => count R f j / (R.card : ℝ)) i) w) =
      (count R (f ∘ run δ w) i : ℝ) - count R f i := by
  classical
  change (∑ q ∈ R, act (pre δ) _ w q) = _
  simp only [action_eval,centered,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [mul_comm (R.card : ℝ),div_mul_cancel₀ _ rpos]
  congr 1
  rw [count,Finset.card_filter]
  norm_cast

omit [DecidableEq Q] in
/-- Arbitrary finite coloring with r nonempty classes, witnessed on true
current starts. No spectrum, stationary letter, root or prescribed
choice of the improving class. -/
theorem short_redistribution (δ : A → Q → Q) (R : Finset Q) (f : Q → J)
    (onto : Function.Surjective f) (multiple : ∃ x ∈ R, ∃ y ∈ R, f x ≠ f y)
    (sync : ∃ (s : List A) (t : Q), ∀ q ∈ R, run δ s q = t) :
    ∃ (u : List A) (i : J), u.length ≤ Fintype.card Q - Fintype.card J + 1 ∧
      count R f i < count R (f ∘ run δ u) i := by
  classical
  obtain ⟨x,hx,y,hy,diff⟩ := multiple
  let _ : Nonempty J := ⟨f x⟩
  have rpos : (R.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x,hx⟩).ne'
  let μ (j : J) : ℝ := count R f j / (R.card : ℝ)
  have unit : ∑ j, μ j = 1 := by
    simp only [μ,←Finset.sum_div,←Nat.cast_sum,count_total,div_self rpos]
  have rank := centered_fiber_rank f onto μ unit
  obtain ⟨s,t,reset⟩ := sync
  have notall : ∃ z ∈ R, f z ≠ f t := by
    by_cases eq : f x = f t
    · exact ⟨y,hy,fun ey => diff (eq.trans ey.symm)⟩
    · exact ⟨x,hx,eq⟩
  have small : count R f (f t) < R.card :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr notall)
  have full : count R (f ∘ run δ s) (f t) = R.card := by
    unfold count
    exact congrArg Finset.card (Finset.filter_eq_self.mpr (fun q hq => congrArg f (reset q hq)))
  have escape : ∃ j w, obs R (act (pre δ) (centered f μ j) w) ≠ 0 := by
    refine ⟨f t,s,?_⟩
    rw [observed δ f R (f t) rpos s,full]
    exact sub_ne_zero.mpr (by exact_mod_cast small.ne')
  obtain ⟨u,j,len,nz⟩ := short_joint_witness (pre δ) (centered f μ) (obs R) escape
  let g (i : J) : ℝ := count R (f ∘ run δ u) i - count R f i
  have nonzero : g j ≠ 0 := by rwa [observed δ f R j rpos u] at nz
  have balanced : 0 ≤ ∑ i, 1 * g i := by
    simp [g,Finset.sum_sub_distrib,←Nat.cast_sum,count_total]
  obtain ⟨i,hi⟩ := positive_readout (fun _ => 1) g (fun _ => by norm_num) balanced ⟨j,nonzero⟩
  have rc := Fintype.card_le_of_surjective f onto
  simp only [Module.finrank_fintype_fun_eq_card] at len
  refine ⟨u,i,by omega,?_⟩
  change (0:ℝ) < (count R (f ∘ run δ u) i : ℝ) - count R f i at hi
  exact_mod_cast (sub_pos.mp hi)

/-- Actual suffix v, all its physical image fibers, and the original real
prefix image R. The bound uses the true rank of v on all physical states,
even when R meets only some of its fibers. -/
theorem real_suffix (δ : A → Q → Q) (R : Finset Q) (v : List A)
    (multiple : 1 < (R.image (run δ v)).card)
    (sync : ∃ (s : List A) (t : Q), ∀ q ∈ R, run δ s q = t) :
    ∃ (u : List A) (i : Q), i ∈ Finset.univ.image (run δ v) ∧
      u.length ≤ Fintype.card Q - (Finset.univ.image (run δ v)).card + 1 ∧
      count R (run δ v) i < count R (run δ (u++v)) i := by
  classical
  let J' := ↥(Finset.univ.image (run δ v))
  let f (q : Q) : J' := ⟨run δ v q,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩⟩
  have onto : Function.Surjective f := by
    intro j
    obtain ⟨q,_,eq⟩ := Finset.mem_image.mp j.property
    exact ⟨q,Subtype.ext eq⟩
  obtain ⟨a,ha,b,hb,hne⟩ := Finset.one_lt_card.mp multiple
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  have diff : f x ≠ f y := fun he => hne (congrArg Subtype.val he)
  obtain ⟨u,i,len,gain⟩ := short_redistribution δ R f onto ⟨x,hx,y,hy,diff⟩ sync
  have card : Fintype.card J' = (Finset.univ.image (run δ v)).card := Fintype.card_coe _
  rw [card] at len
  refine ⟨u,i.val,i.property,len,?_⟩
  have feq (q : Q) : f q = i ↔ run δ v q = i.val := Subtype.ext_iff
  simpa only [count,Function.comp_apply,feq,Cerny57.RelativeCut.run_append] using gain

/-- If the previous occupied fiber occupancies all agree across the r
nonempty terminal classes, the improved class exceeds their old common
maximum. This conclusion uses that extra equidistribution condition. -/
theorem equal_fibers (δ : A → Q → Q) (R : Finset Q) (v : List A)
    (multiple : 1 < (R.image (run δ v)).card)
    (sync : ∃ (s : List A) (t : Q), ∀ q ∈ R, run δ s q = t)
    (e : Nat) (equal : ∀ i ∈ Finset.univ.image (run δ v), count R (run δ v) i = e) :
    ∃ (u : List A) (i : Q), u.length ≤ Fintype.card Q - (Finset.univ.image (run δ v)).card + 1 ∧
      e < count R (run δ (u++v)) i := by
  obtain ⟨u,i,hi,len,grow⟩ := real_suffix δ R v multiple sync
  exact ⟨u,i,len,(equal i hi) ▸ grow⟩

#print axioms centered_fiber_rank
#print axioms short_redistribution
#print axioms real_suffix
#print axioms equal_fibers

end Dynamics
end Cerny57.Redistribution
