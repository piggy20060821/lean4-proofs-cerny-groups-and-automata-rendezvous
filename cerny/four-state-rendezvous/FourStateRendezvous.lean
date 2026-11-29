import Mathlib

/-! The timed prefix of a low-rank word, the multiplicity of its double fibres,
and the rational estimates used for the four-state rendezvous bound. -/
namespace FourStateRendezvous
open Finset
variable {Q A : Type} [Fintype Q] [DecidableEq Q]

def run (δ : A → Q → Q) : List A → Q → Q
  | [], x => x
  | a :: w, x => run δ w (δ a x)

def rank (f : Q → Q) : ℕ := (univ.image f).card
def fibre (f : Q → Q) (y : Q) : Finset Q := univ.filter (fun x ↦ f x = y)

omit [Fintype Q] [DecidableEq Q] in
theorem run_append (δ : A → Q → Q) (u v : List A) (x : Q) :
    run δ (u ++ v) x = run δ v (run δ u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih _

theorem product_rank (f g : Q → Q) :
    rank f + rank g ≤ rank (g ∘ f) + Fintype.card Q := by
  classical
  let s := univ.image f
  have cover : univ.image g ⊆ (s.image g) ∪ (sᶜ.image g) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    by_cases hx : x ∈ s
    · exact mem_union_left _ (mem_image_of_mem g hx)
    · exact mem_union_right _ (mem_image_of_mem g (mem_compl.mpr hx))
  have h := card_le_card cover
  have h' := card_union_le (s.image g) (sᶜ.image g)
  have k : (sᶜ.image g).card ≤ sᶜ.card := card_image_le
  have hS : (s.image g).card = rank (g ∘ f) := by simp [s,rank,image_image]
  have total : sᶜ.card + s.card = Fintype.card Q := by simp
  change s.card + (univ.image g).card ≤ _
  omega

/-- The early prefix and the bounded suffix are taken from the same physical word. -/
theorem timed_cut (δ : A → Q → Q) (u : List A) (t n r : ℕ) (ht : 0 < t)
    (horizon : u.length ≤ t+n-1)
    (early : ∀ p : List A, p.length < t → ∀ y, (fibre (run δ p) y).card ≤ 2)
    (short : ∀ v : List A, v.length ≤ n → r ≤ rank (run δ v)) :
    ∃ p v : List A, u = p ++ v ∧ p.length < t ∧ v.length ≤ n ∧
      (∀ y, (fibre (run δ p) y).card ≤ 2) ∧
      rank (run δ p) + r ≤ rank (run δ u) + Fintype.card Q := by
  let p := u.take (t-1)
  let v := u.drop (t-1)
  have cut : p ++ v = u := List.take_append_drop _ _
  have hp : p.length < t := by simp [p]; omega
  have hv : v.length ≤ n := by simp [v]; omega
  have eq : run δ v ∘ run δ p = run δ u := by
    funext x
    rw [← cut, run_append]
    rfl
  have h := product_rank (run δ p) (run δ v)
  rw [eq] at h
  exact ⟨p,v,cut.symm,hp,hv,early p hp,by have := short v hv; omega⟩

/-- Count double fibres by subtracting the number of nonempty fibres from the count of states. -/
theorem double_fibres (f : Q → Q) (early : ∀ y, (fibre f y).card ≤ 2) :
    (univ.filter (fun y ↦ (fibre f y).card = 2)).card + rank f = Fintype.card Q := by
  classical
  let D := univ.filter (fun y ↦ (fibre f y).card = 2)
  let I := univ.image f
  have counts (y : Q) : (fibre f y).card =
      (if y ∈ D then 1 else 0) + (if y ∈ I then 1 else 0) := by
    have pos : y ∈ I ↔ 0 < (fibre f y).card := by simp [I,fibre,card_pos,Finset.Nonempty]
    have dm : y ∈ D ↔ (fibre f y).card = 2 := by simp [D]
    have num (k : ℕ) (hk : k ≤ 2) : k =
        (if k = 2 then 1 else 0) + (if 0 < k then 1 else 0) := by
      interval_cases k <;> decide
    simpa only [dm,pos] using num (fibre f y).card (early y)
  have total : ∑ y, (fibre f y).card = Fintype.card Q := by
    simpa [fibre] using (sum_card_fiberwise_eq_card_filter (univ : Finset Q) univ f)
  simp_rw [counts] at total
  simpa [Finset.sum_add_distrib,D,I,rank] using total

/-- The two nontrivial quadratic coefficient comparisons in the last case split. -/
theorem coefficient_bounds (n : ℝ) (hn : 0 ≤ n) :
    n + ((9*n/11+2)*(9*n/11+1))/2 ≤ 81/242*n^2+3*n+1 ∧
    n + n^2/11 + ((23*n/33+2)*(23*n/33+1))/2 ≤ 81/242*n^2+3*n+1 := by
  constructor <;> nlinarith [sq_nonneg n]

/-- Assemble the rank, pair-counting and timed-cut inequalities of the article. -/
theorem combine (n r R t T : ℝ) (hn : 4 ≤ n) (hr : 0 ≤ r) (rn : r ≤ n) (hR : 0 ≤ R)
    (small : t ≤ n → T ≤ n^2/3+3*n+1)
    (early : n < t → T ≤ n+(r+2)*(r+1)/2)
    (three : n < t → t ≤ n+n*(n-r)/2+1)
    (four : T ≤ t+n+n*(n-R)/2)
    (cut : n < t → 1 < r-R → T ≤ t-1+(n-r+R+2)*(n-r+R+1)/2) :
    T ≤ 81/242*n^2+3*n+1 := by
  have nn : 0 ≤ n := by linarith
  have mono (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
      (x+2)*(x+1)/2 ≤ (y+2)*(y+1)/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y+3 by linarith)]
  obtain ⟨c₁,c₂⟩ := coefficient_bounds n nn
  by_cases s : t ≤ n
  · nlinarith [small s, sq_nonneg n]
  have late : n < t := lt_of_not_ge s
  by_cases a : r ≤ 9*n/11
  · linarith [early late,mono r _ hr a]
  have tbd : t ≤ n+n^2/11+1 := by
    nlinarith [three late,mul_nonneg nn (show 0 ≤ r-9*n/11 by linarith)]
  by_cases b : 17*n/33 ≤ R
  · nlinarith [mul_nonneg nn (sub_nonneg.mpr b),sq_nonneg n]
  have gap : 1 < r-R := by linarith
  have bound := mono (n-r+R) (23*n/33) (by linarith) (by linarith)
  linarith [cut late gap]

#print axioms combine

#print axioms timed_cut
#print axioms double_fibres
#print axioms coefficient_bounds
end FourStateRendezvous
