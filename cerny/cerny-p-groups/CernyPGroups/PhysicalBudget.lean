import CernyPGroups.FixedReturn

/-! Count the literal entrance after every extension. A shorter singular
first excursion gives the exact one-cluster total and the square corollary. -/
namespace Cerny64.PhysicalBudget
open LivePairs53 (run)
open Cerny57.RelativeCut (run_append)
open Cerny63.FixedReturn (pre short_singular grow_to_full)
variable {Q A : Type} [Fintype Q] [DecidableEq Q]

private theorem total_arithmetic {n m h k : ℕ} (large : 2 ≤ m) (sub : m ≤ n)
    (short : k ≤ n-m+1+h) :
    h+k+(m-2)*(n+h) ≤ (m-1)*(n-1)+m*h := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le large
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le sub
  have up : k ≤ s+1+h := by omega
  have m₂ : 2+r-2=r := by omega
  have m₁ : 2+r-1=r+1 := by omega
  have n₁ : 2+r+s-1=r+s+1 := by omega
  rw [m₂,m₁,n₁]
  nlinarith

private theorem compare_square {n m h : ℕ} (large : 2 ≤ m) (sub : m ≤ n) (short : h ≤ n-m) :
    (m-1)*(n-1)+m*h ≤ (n-1)^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le large
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le sub
  have up : h ≤ s := by omega
  have m₁ : 2+r-1=r+1 := by omega
  have n₁ : 2+r+s-1=r+s+1 := by omega
  rw [m₁,n₁]
  calc
    _ ≤ (r+1)*(r+s+1)+(2+r)*s := by gcongr
    _ ≤ _ := by cases s <;> nlinarith

theorem physical_budget (δ : A → Q → Q) (I : Finset Q) (v : List A)
    (large : 1<I.card) (enters : ∀ x,run δ v x∈I)
    (sync : ∃ w : List A, ∃ z, ∀ x∈I,run δ w x=z)
    (extend : ∀ S⊆I,0<S.card → S.card<I.card →
      ∃ u : List A,u.length ≤ Fintype.card Q ∧ S.card<(pre δ I (u++v) S).card) :
    ∃ W : List A,(∃z,∀x,run δ W x=z) ∧
      W.length ≤ (I.card-1)*(Fintype.card Q-1)+I.card*v.length := by
  classical
  obtain ⟨u,short,x,hx,y,hy,ne,same⟩ := short_singular δ I v enters large sync
  let z := run δ (u++v) x
  have two : 1<(pre δ I (u++v) {z}).card := Finset.one_lt_card.mpr
    ⟨x,Finset.mem_filter.mpr ⟨hx,by simp [z]⟩,y,
      Finset.mem_filter.mpr ⟨hy,by simpa [z] using same.symm⟩,ne⟩
  obtain ⟨w,ok,cost⟩ := grow_to_full δ I z (Fintype.card Q+v.length) (fun S hs hp hm ↦ by
    obtain ⟨p,len,gain⟩ := extend S hs hp hm
    exact ⟨p++v,by simpa using len,fun q _ ↦ by rw [run_append]; exact enters _,gain⟩) (u++v) (by omega)
  refine ⟨v++w,⟨z,fun q ↦ by rw [run_append]; exact ok _ (enters q)⟩,?_⟩
  have perStep := Nat.mul_le_mul_right (Fintype.card Q+v.length)
    (show I.card-(pre δ I (u++v) {z}).card ≤ I.card-2 by omega)
  have maxFirst : (u++v).length ≤ Fintype.card Q-I.card+1+v.length := by simpa using short
  have final := total_arithmetic large (Finset.card_le_univ I) maxFirst
  simp only [List.length_append]
  omega

theorem physical_square (δ : A → Q → Q) (I : Finset Q) (v : List A)
    (large : 1<I.card) (short : v.length ≤ Fintype.card Q-I.card)
    (enters : ∀ x,run δ v x∈I) (sync : ∃ w : List A, ∃ z, ∀ x∈I,run δ w x=z)
    (extend : ∀ S⊆I,0<S.card → S.card<I.card →
      ∃ u : List A,u.length ≤ Fintype.card Q ∧ S.card<(pre δ I (u++v) S).card) :
    ∃ W : List A,(∃z,∀x,run δ W x=z) ∧ W.length ≤ (Fintype.card Q-1)^2 := by
  obtain ⟨W,ok,len⟩ := physical_budget δ I v large enters sync extend
  exact ⟨W,ok,len.trans (compare_square large (Finset.card_le_univ I) short)⟩

#print axioms physical_budget
#print axioms physical_square
end Cerny64.PhysicalBudget
