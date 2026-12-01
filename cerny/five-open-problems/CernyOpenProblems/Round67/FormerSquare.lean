import CernyOpenProblems.Round67.FormerInduction
import CernyOpenProblems.Round67.FormerPackingLift

/-! A numerical packing bound and the square region for machines in which every
nonconstant word has rank at least r. All divisions are natural-number floors. -/
namespace Cerny67.FormerSquare

/-- Uniform packing allowance for the entire induction, including all smaller quotients. -/
theorem pack_choice (n r : ℕ) (hr : 2 ≤ r) (X : Type) [Fintype X] [DecidableEq X]
    (hn : Fintype.card X ≤ n) (s : ℕ) (hs : r ≤ s) (k : ℕ) (T : Fin k → Finset X)
    (size : ∀ i,(T i).card=s) (inter : ∀ i j,i ≠ j → (T i ∩ T j).card ≤ 1) :
    k ≤ n.choose 2/r.choose 2 := by
  have packs := FormerPacking.count_pairs k s T size inter
  apply (Nat.le_div_iff_mul_le (Nat.choose_pos hr)).mpr
  exact ((Nat.mul_le_mul_left k (Nat.choose_le_choose 2 hs)).trans packs).trans
    (Nat.choose_le_choose 2 hn)

/-- Number of paid layers times the uniform capacity of one layer. -/
def price (n r : ℕ) := ((n-1)/(r-1)) * (n.choose 2/r.choose 2)

theorem divide_layers (n r j : ℕ) (hr : 2 ≤ r) (layers : j*(r-1)+1 ≤ n) :
    j*(n.choose 2/r.choose 2)  ≤  price n r := by
  have enter : j ≤ (n-1)/(r-1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  exact Nat.mul_le_mul_right _ enter

private theorem two_choose (x : ℕ) : 2*x.choose 2=x*(x-1) := by
  simpa [Nat.descFactorial_succ,Nat.factorial_two,Nat.mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose x 2).symm

theorem price_square (n r : ℕ) (hr : 2 ≤ r) (region : n ≤ r*(r-1)^2) :
    price n r  ≤  (n-1)^2 := by
  let j := (n-1)/(r-1)
  let M := n.choose 2/r.choose 2
  let D := r*(r-1)^2
  have pos : 0<D := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hj : j*(r-1) ≤ n-1 := Nat.div_mul_le_self _ _
  have pairs : M*r.choose 2 ≤ n.choose 2 := Nat.div_mul_le_self _ _
  have capacity : M*(r*(r-1))  ≤  n*(n-1) := calc
    _ = 2*(M*r.choose 2) := by rw [←two_choose]; ring
    _  ≤  2*n.choose 2 := Nat.mul_le_mul_left 2 pairs
    _ = _ := two_choose _
  have scaled : price n r * D  ≤  (n-1)^2 * D := calc
    _ = (j*(r-1))*(M*(r*(r-1))) := by change (j*M)*(r*(r-1)^2)=_; ring
    _  ≤  (n-1)*(n*(n-1)) := Nat.mul_le_mul hj capacity
    _ = (n-1)^2*n := by ring
    _  ≤  _ := Nat.mul_le_mul_left _ region
  exact (Nat.mul_le_mul_right_iff pos).mp scaled

variable {A Q : Type} [Fintype Q] [DecidableEq Q]

/-- It suffices to bound families of r-element subsets of the original Q.
The intermediate quotients and the larger block sizes require no hypotheses. -/
theorem packing_bound (δ : A → Q → Q) (r M : ℕ) (hr : 2 ≤ r)
    (gap : ∀ w : List A, 2 ≤ FormerQuotient.rank δ w → r ≤ FormerQuotient.rank δ w)
    (sync : ∃ w : List A, ∃ q, ∀ x, Cerny58.run δ w x=q)
    (pack : ∀ k (T : Fin k → Finset Q), (∀ i, (T i).card = r) →
      (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) → k ≤ M) :
    ∃ w : List A, ∃ q, w.length ≤ ((Fintype.card Q - 1)/(r-1))*M ∧
      ∀ x, Cerny58.run δ w x = q := by
  have non : Nonempty Q := ⟨sync.choose_spec.choose⟩
  obtain ⟨w,j,q,cost,drop,flat⟩ := FormerInduction.budget δ r M hr non gap sync
    (fun _ _ _ ground s hs ↦ FormerPackingLift.transfer r s M ground hs pack)
  have hj : j ≤ (Fintype.card Q - 1)/(r-1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  exact ⟨w,q,cost.trans (Nat.mul_le_mul_right _ hj),flat⟩

/-- Explicit integral reset bound from the physical nonconstant-rank gap, with
no semisimplicity or connectivity assumptions. -/
theorem floor_bound (δ : A → Q → Q) (r : ℕ) (hr : 2 ≤ r)
    (gap : ∀ w : List A, 2 ≤ FormerQuotient.rank δ w → r ≤ FormerQuotient.rank δ w)
    (sync : ∃ w : List A, ∃ q, ∀ x, Cerny58.run δ w x=q) :
    ∃ w : List A, ∃ q, w.length ≤ price (Fintype.card Q) r ∧ ∀ x,Cerny58.run δ w x=q := by
  have non : Nonempty Q := ⟨sync.choose_spec.choose⟩
  let M := (Fintype.card Q).choose 2/r.choose 2
  obtain ⟨u,j,q,hu,hj,reset⟩ := FormerInduction.budget δ r M hr non gap sync
    (pack_choice (Fintype.card Q) r hr)
  exact ⟨u,q,hu.trans (divide_layers _ _ _ hr hj),reset⟩

/-- Any synchronizing n-state DFA with no nonconstant word below rank r
satisfies the Cerny bound throughout the region n ≤ r*(r-1)^2. -/
theorem square (δ : A → Q → Q) (r : ℕ) (hr : 2 ≤ r)
    (gap : ∀ w : List A, 2 ≤ FormerQuotient.rank δ w → r ≤ FormerQuotient.rank δ w)
    (sync : ∃ w : List A, ∃ q, ∀ x,Cerny58.run δ w x=q)
    (region : Fintype.card Q ≤ r*(r-1)^2) :
    ∃ w : List A, ∃ q, w.length ≤ (Fintype.card Q-1)^2 ∧ ∀ x,Cerny58.run δ w x=q := by
  obtain ⟨w,q,hw,done⟩ := floor_bound δ r hr gap sync
  exact ⟨w,q,hw.trans (price_square _ _ hr region),done⟩

end Cerny67.FormerSquare
#print axioms Cerny67.FormerSquare.pack_choice
#print axioms Cerny67.FormerSquare.price_square
#print axioms Cerny67.FormerSquare.packing_bound
#print axioms Cerny67.FormerSquare.floor_bound
#print axioms Cerny67.FormerSquare.square
