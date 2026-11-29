import CernyPGroups.PencilLayer

namespace Cerny56.Pencil
open Polynomial
open scoped BigOperators Polynomial

variable {K I : Type} [Fintype K] [Fintype I] [DecidableEq I]

/-- Enumerate all literal words of length j, retaining multiplicities
when different input words induce the same transformation. -/
def wordSum {R : Type} [AddCommMonoid R] : Nat → (List K → R) → R
  | 0, F => F []
  | j+1, F => ∑ k, wordSum j (fun w => F (k::w))

private theorem move_sum {R S : Type} [AddCommMonoid R] [AddCommMonoid S]
    (f : R →+ S) (j : Nat) (G : List K → R) :
    f (wordSum j G) = wordSum j (fun w => f (G w)) := by
  induction j generalizing G with
  | zero => rfl
  | succ j ih => simp only [wordSum,map_sum,ih]

private theorem all_nonpos (j : Nat) (F : List K → ℚ)
    (h : ∀ w, w.length = j → F w ≤ 0) : wordSum j F ≤ 0 := by
  induction j generalizing F with
  | zero => exact h [] rfl
  | succ j ih =>
    apply Finset.sum_nonpos
    exact fun k _ => ih _ (fun w hw => h (k::w) (by simp [hw]))

private theorem each_zero (j : Nat) (F : List K → ℚ)
    (h : ∀ w, w.length = j → F w ≤ 0) (z : wordSum j F = 0)
    (w : List K) (hw : w.length = j) : F w = 0 := by
  induction w generalizing j F with
  | nil => subst j; exact z
  | cons k w ih =>
    subst j
    let G (b : K) := wordSum w.length (fun v => F (b::v))
    have ns (b : K) (_ : b ∈ Finset.univ) : G b ≤ 0 :=
      all_nonpos _ _ (fun v hv => h _ (by simp [hv]))
    exact ih w.length (fun v => F (k::v)) (fun v hv => h _ (by simp [hv]))
      ((Finset.sum_eq_zero_iff_of_nonpos ns).mp z k (Finset.mem_univ k)) rfl

/-- All powers of a sum of letter matrices expand as ordered literal words. -/
private theorem power_letters {R : Type} [Semiring R] (B : K → R) (j : Nat) :
    (∑ k, B k)^j = wordSum j (fun w => (w.map B).prod) := by
  induction j with
  | zero => simp [wordSum]
  | succ j ih =>
    rw [pow_succ',ih,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact move_sum (AddMonoidHom.mulLeft (B k)) j _

noncomputable def letterPencil (M : K → Matrix I I ℚ) (cost : K → ℕ) : Matrix I I ℚ[X] :=
  ∑ k, (X : ℚ[X])^(cost k) • (M k).map C

omit [Fintype K] in
private theorem weighted_product (M : K → Matrix I I ℚ) (cost : K → ℕ) (w : List K) :
    (w.map (fun k => (X : ℚ[X])^(cost k) • (M k).map C)).prod =
    (X : ℚ[X])^((w.map cost).sum) • ((w.map M).prod).map C := by
  induction w with
  | nil => simp [Matrix.map_one]
  | cons k w ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,pow_add]
    rw [Matrix.smul_mul, Matrix.mul_smul,smul_smul,Matrix.map_mul]

/-- Coefficients of a single matrix power count actual words with the
chosen total cost. obs is the ordinary scalar readout on their products. -/
theorem coeff_actual_words (M : K → Matrix I I ℚ) (cost : K → ℕ)
    (L : Matrix I I ℚ[X] →ₗ[ℚ[X]] ℚ[X]) (obs : List K → ℚ)
    (constant : ∀ w, L (((w.map M).prod).map C) = C (obs w)) (j i : Nat) :
    (L ((letterPencil M cost)^j)).coeff i =
      wordSum j (fun w => if (w.map cost).sum = i then obs w else 0) := by
  rw [letterPencil,power_letters]
  let read := (Polynomial.lcoeff ℚ i).toAddMonoidHom.comp L.toAddMonoidHom
  change read (wordSum j _) = _
  rw [move_sum read]
  congr 1
  funext w
  change (L _).coeff i = _
  simp only [weighted_product,map_smul,constant,smul_eq_mul]
  simp [eq_comm]

private theorem all_zero (j : Nat) (F : List K → ℚ)
    (h : ∀ w, w.length = j → F w = 0) : wordSum j F = 0 := by
  induction j generalizing F with
  | zero => exact h [] rfl
  | succ j ih =>
    apply Finset.sum_eq_zero
    exact fun k _ => ih _ (fun w hw => h _ (by simp [hw]))

/-- Under the honest lower-degree induction hypothesis and the one-sided
bound on the current degree, Cayley–Hamilton forces every individual real
word in the annulus to have zero readout. The alphabet may have arbitrary
size or repeated transformations. -/
theorem actual_annular_each (M : K → Matrix I I ℚ) (cost : K → ℕ)
    (L : Matrix I I ℚ[X] →ₗ[ℚ[X]] ℚ[X]) (obs : List K → ℚ)
    (constant : ∀ w, L (((w.map M).prod).map C) = C (obs w)) (r t : Nat)
    (shape : ∀ j ≤ Fintype.card I,
      ((letterPencil M cost).map (Polynomial.constantCoeff : ℚ[X] →+* ℚ)).charpoly.coeff j
      = if t ≤ j then 1 else 0)
    (lower : ∀ w, w.length ≤ Fintype.card I → (w.map cost).sum < r → obs w = 0)
    (sign : ∀ w, w.length ≤ Fintype.card I → (w.map cost).sum = r → obs w ≤ 0)
    (u : List K) (window₁ : t ≤ u.length) (window₂ : u.length ≤ Fintype.card I)
    (grade : (u.map cost).sum = r) : obs u = 0 := by
  let F (i : Nat) (w : List K) : ℚ := if (w.map cost).sum = i then obs w else 0
  have low (j : Nat) (hj : j ≤ Fintype.card I) (i : Nat) (hi : i < r) :
      (L ((letterPencil M cost)^j)).coeff i = 0 := by
    rw [coeff_actual_words M cost L obs constant]
    apply all_zero
    intro w hw
    split
    · exact lower w (hw ▸ hj) (by omega)
    · rfl
  have nonpos (j : Nat) (hj : j ≤ Fintype.card I) (w : List K) (hw : w.length = j) :
      F r w ≤ 0 := by
    dsimp [F]
    split
    · exact sign w (hw ▸ hj) (by assumption)
    · rfl
  have alln (j : Nat) (hj : j ≤ Fintype.card I) :
      (L ((letterPencil M cost)^j)).coeff r ≤ 0 := by
    rw [coeff_actual_words M cost L obs constant]
    exact all_nonpos j _ (nonpos j hj)
  have az := annular_each (letterPencil M cost) L r t shape low alln u.length window₁ window₂
  rw [coeff_actual_words M cost L obs constant] at az
  have ez := each_zero u.length (F r) (nonpos _ window₂) az u rfl
  simpa [F,grade] using ez

#print axioms coeff_actual_words
#print axioms actual_annular_each

end Cerny56.Pencil
