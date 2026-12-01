import CernyOpenProblems.Round67.FormerLayer
import CernyOpenProblems.Round67.FormerPacking
import CernyOpenProblems.Round67.FormerQuotient

namespace Cerny67.FormerInduction
open Cerny58 FormerQuotient

abbrev UniformPack (N r M : ℕ) := ∀ (X : Type) [Fintype X] [DecidableEq X],
  Fintype.card X ≤ N → ∀ s : ℕ, r ≤ s → ∀ k (T : Fin k → Finset X),
  (∀ i, (T i).card = s) → (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) → k ≤ M

private theorem recBudget {A : Type} (N r M : ℕ) (hr : 2 ≤ r) (pack : UniformPack N r M)
    (n : ℕ) : ∀ (X : Type) [Fintype X] [DecidableEq X] (δ : A → X → X),
    n ≤ N → Fintype.card X = n → Nonempty X →
    (∀ w : List A, 2 ≤ rank δ w → r ≤ rank δ w) →
    (∃ w : List A, ∃ q, ∀ x, run δ w x=q) →
    ∃ u : List A, ∃ j : ℕ, ∃ q, u.length ≤ j*M ∧ j*(r-1)+1 ≤ Fintype.card X ∧
      ∀ x, run δ u x=q := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ δ cap card non gap sync
    by_cases tiny : n ≤ 1
    · have one : (Finset.univ : Finset X).card ≤ 1 := by simpa [card] using tiny
      have positive : 0 < Fintype.card X := Fintype.card_pos_iff.mpr non
      let q := Classical.choice non
      exact ⟨[],0,q,by simp,by simp only [Nat.zero_mul,Nat.zero_add]; omega,
        fun x ↦ Finset.card_le_one.mp one x (Finset.mem_univ x) q (Finset.mem_univ q)⟩
    let P (s : ℕ) := 2 ≤ s ∧ ∃ p : List A, rank δ p = s
    have idrank : rank δ ([] : List A) = n := by simpa [rank, imageOf, run] using card
    have hasMin : ∃ s, P s := ⟨n, by omega, [], idrank⟩
    let s := Nat.find hasMin
    obtain ⟨hs, p, hp⟩ : P s := Nat.find_spec hasMin
    have rg : r ≤ s := hp ▸ gap p (hp ▸ hs)
    have minimal (w : List A) : rank δ w ≤ 1 ∨ s ≤ rank δ w := by
      by_cases two : 2 ≤ rank δ w
      · exact Or.inr (Nat.find_min' hasMin ⟨two,w,rfl⟩)
      · exact Or.inl (by omega)
    let F : Set (Finset X) := {R | ∃ a : List A, R = imageOf δ Finset.univ a ∧ R.card = s}
    have member : imageOf δ Finset.univ p ∈ F := ⟨p,rfl,hp⟩
    have closed (R : Finset X) (hR : R ∈ F) (v : List A) :
        (imageOf δ R v).card ≤ 1 ∨ imageOf δ R v ∈ F := by
      obtain ⟨a,rfl,sz⟩ := hR
      have alt := minimal (a++v)
      unfold rank at alt
      rw [FormerLayer.append_image] at alt
      rcases alt with h|h
      · exact Or.inl h
      · have upper : (imageOf δ (imageOf δ Finset.univ a) v).card ≤
            (imageOf δ Finset.univ a).card := Finset.card_image_le
        exact Or.inr ⟨a++v,(FormerLayer.append_image δ Finset.univ a v).symm, by omega⟩
    have can : ∃ w : List A, rank δ w ≤ 1 := by
      obtain ⟨w,q,hw⟩ := sync
      refine ⟨w, Finset.card_le_one.mpr ?_⟩
      intro y hy z hz
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hz
      exact (hw x).trans (hw t).symm
    have price (R : Finset X) (hR : R ∈ F) (v : List A) (big : 1 < (imageOf δ R v).card) :
        s ≤ (imageOf δ R v).card ∧ ∃ w : List A, w.length ≤ M ∧
        (imageOf δ (imageOf δ R v) w).card ≤ 1 := by
      rcases closed R hR v with small|mem
      · omega
      obtain ⟨a,eq,sz⟩ := mem
      refine ⟨sz.ge, ?_⟩
      rw [eq] at sz ⊢
      exact FormerPacking.from_prefix δ a s M hs sz minimal can (pack X (card ▸ cap) s rg)
    obtain ⟨v,j,good,cost,count⟩ := FormerLayer.layer δ F s M hs price
    have pos : 0 < j := by
      by_contra! h
      have zero : j=0 := by omega
      have vl : v.length=0 := by simpa [zero] using cost
      have empty := List.length_eq_zero_iff.mp vl
      have one := good _ member
      rw [empty] at one
      have le : rank δ p ≤ 1 := by simpa [imageOf,run,rank] using one
      omega
    let D := FormerLayer.indist δ F
    have size := FormerQuotient.size_le δ v D
      (fun a _ _ h ↦ FormerLayer.stable δ F (fun R h a ↦ closed R h [a]) a h)
      (fun _ _ h ↦ h v good)
    let m := Fintype.card (State δ v)
    change m ≤ Nat.card (Quotient (FormerLayer.indist δ F)) at size
    have spend : 0 < j*(s-1) := Nat.mul_pos pos (by omega)
    have smaller : m<n := by omega
    have dec : j*(r-1)+m ≤ n := by
      have e := Nat.mul_le_mul_left j (show r-1 ≤ s-1 by omega)
      omega
    have inhabitedQ : Nonempty (State δ v) := ⟨project δ v (Classical.choice non)⟩
    have qsync : ∃ w : List A, ∃ q, ∀ x, run (step δ v) w x=q := by
      obtain ⟨w,q,eq⟩ := sync
      exact ⟨w,project δ v q,project_reset δ v w q eq⟩
    obtain ⟨u,i,c,cu,ci,flat⟩ := ih m smaller (State δ v) (step δ v) (by omega) rfl
      inhabitedQ (quotient_former δ v r gap) qsync
    obtain ⟨q,hq⟩ := lift_reset δ v u c flat
    refine ⟨u++v,i+j,q,?_,?_,hq⟩
    · rw [List.length_append,Nat.add_mul]
      omega
    · change i*(r-1)+1 ≤ m at ci
      rw [Nat.add_mul]
      omega

/-- Every phase spends r−1 state degrees of freedom and costs at most a two-packing. -/
theorem budget {Q A : Type} [Fintype Q] [DecidableEq Q]
    (δ : A → Q → Q) (r M : ℕ) (hr : 2 ≤ r) (non : Nonempty Q)
    (gap : ∀ w : List A, 2 ≤ rank δ w → r ≤ rank δ w)
    (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x=q)
    (pack : UniformPack (Fintype.card Q) r M) :
    ∃ u : List A, ∃ j : ℕ, ∃ q, u.length≤j*M ∧ j*(r-1)+1≤Fintype.card Q ∧
      ∀ x, run δ u x=q :=
  recBudget (Fintype.card Q) r M hr pack (Fintype.card Q) Q δ le_rfl rfl non gap sync

#print axioms budget
end Cerny67.FormerInduction
