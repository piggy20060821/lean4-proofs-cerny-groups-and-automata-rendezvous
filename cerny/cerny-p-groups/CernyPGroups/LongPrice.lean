import CernyPGroups.SuffixLibrary

/-! Physical words whose endpoint menus are uniform from each state. -/
namespace Cerny71.LongPrice
open LivePairs53 (run)
open Cerny57.RelativeCut (pull mass run_append)
open Cerny57.SuffixLibrary (column seedSpace short_library)
variable {A Q : Type} [Fintype Q] [DecidableEq Q]

/-- A long allowance for the final physical menu word and at most n−1 letters
for a true prefix. Uniformity in each row suffices, even for nonpermutation menu words. -/
theorem grows (δ : A → Q → Q) (v : Q → List A) (D : ℕ)
    (short : ∀ j, (v j).length ≤ D)
    (uniform : ∀ x, Function.Bijective (fun j ↦ run δ (v j) x))
    (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x=q)
    (S : Finset Q) (non : S.Nonempty) (small : S.card < Fintype.card Q) :
    ∃ w : List A, w.length ≤ D + Fintype.card Q - 1 ∧ S.card < (pull δ w S).card := by
  classical
  obtain ⟨y,hy⟩ := non
  have num : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast (show 0<Fintype.card Q by omega)
  let ρ : ℝ := S.card / Fintype.card Q
  have center : (Fintype.card Q : ℝ)*ρ=S.card := by
    dsimp [ρ]; field_simp
  have lt : ρ < 1 := by
    apply (div_lt_iff₀ num).mpr
    simpa using (show (S.card : ℝ) < Fintype.card Q by exact_mod_cast small)
  have average (x : Q) : 0 ≤ ∑ j : Q, (1 : ℝ) * column δ S ρ (v j) x := by
    let e : Q ≃ Q := Equiv.ofBijective _ (uniform x)
    have count : (∑ j : Q, if run δ (v j) x ∈ S then (1:ℝ) else 0) = S.card := by
      calc
        _ = ∑ j : Q, (fun q ↦ if q ∈ S then (1:ℝ) else 0) (e j) := rfl
        _ = ∑ q : Q, if q ∈ S then (1:ℝ) else 0 := e.sum_comp (fun q : Q ↦ if q ∈ S then (1:ℝ) else 0)
        _ = _ := by simp
    simp only [one_mul,column,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul, count,center,sub_self,le_refl]
  obtain ⟨w,q,hq⟩ := sync
  obtain ⟨j,hj⟩ := (uniform q).2 y
  change run δ (v j) q = y at hj
  have full : pull δ (w++v j) S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Cerny57.RelativeCut.mem_pull,run_append,hq,hj]
    exact hy
  have long : ((Finset.univ : Finset Q).card : ℝ)*ρ < mass (Finset.univ : Finset Q) (pull δ (w++v j) S) := by
    rw [full,mass,Finset.inter_self,Finset.card_univ,center]
    exact_mod_cast small
  obtain ⟨u,i,_,cost,more⟩ := short_library δ Finset.univ S ρ v D short
    (fun _ ↦ 1) (by simp) average ⟨w,j,long⟩
  have nz : column δ S ρ (v j) ≠ 0 := by
    intro eq
    have atq := congrFun eq q
    simp [column,hj,hy] at atq
    linarith
  have inside : Submodule.span ℝ {column δ S ρ (v j)} ≤
      seedSpace (F:=ℝ) (fun k ↦ column δ S ρ (v k)) := by
    apply Submodule.span_mono
    exact Set.singleton_subset_iff.mpr ⟨j,rfl⟩
  have rank := Submodule.finrank_mono inside
  rw [finrank_span_singleton nz] at rank
  have npos : 0 < Fintype.card Q := by omega
  refine ⟨u++v i,by omega,?_⟩
  rw [Finset.card_univ,center,mass,Finset.univ_inter] at more
  exact_mod_cast more

end Cerny71.LongPrice
#print axioms Cerny71.LongPrice.grows
