import CernyOpenProblems.Round67.FormerSquare

namespace Cerny67.Rodaro
open Cerny58

variable (Q : Type) [Fintype Q] [DecidableEq Q]

def packingSizes (r : ℕ) : Set ℕ :=
  {k | ∃ T : Fin k → Finset Q, (∀ i, (T i).card = r) ∧
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1)}

noncomputable def packingNumber (r : ℕ) : ℕ := sSup (packingSizes Q r)

private theorem packing_bounded {r : ℕ} (hr : 2 ≤ r) :
    BddAbove (packingSizes Q r) := by
  refine ⟨(Fintype.card Q).choose 2 / r.choose 2, ?_⟩
  rintro k ⟨T, size, overlap⟩
  exact FormerPacking.pair_budget r hr k T size overlap

theorem packing_le {r k : ℕ} (hr : 2 ≤ r)
    (T : Fin k → Finset Q) (size : ∀ i, (T i).card = r)
    (overlap : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) :
    k ≤ packingNumber Q r :=
  le_csSup (packing_bounded Q hr) ⟨T,size,overlap⟩

variable {Q} {A : Type}

/-- The bound for a physical reset word, using the actual packing number D(2,r,n). -/
theorem reset_packing_bound (δ : A → Q → Q) (r : ℕ) (hr : 2 ≤ r)
    (gap : ∀ w : List A, 2 ≤ FormerQuotient.rank δ w → r ≤ FormerQuotient.rank δ w)
    (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x = q) :
    ∃ w : List A, ∃ q, w.length ≤ ((Fintype.card Q - 1)/(r-1)) * packingNumber Q r ∧
      ∀ x, run δ w x = q :=
  FormerSquare.packing_bound δ r (packingNumber Q r) hr gap sync
    (fun _ T sz ov => packing_le Q hr T sz ov)

/-- Coordinate form of a word acting as zero on the complex augmentation space. -/
def ZeroOnAugmentation (δ : A → Q → Q) (w : List A) : Prop :=
  ∀ f : Q → ℂ, (∑ x, f x) = 0 → ∀ y, (∑ x, if run δ w x = y then f x else 0) = 0

theorem zero_on_augmentation_of_reset (δ : A → Q → Q) (w : List A) (q : Q)
    (flat : ∀ x, run δ w x = q) : ZeroOnAugmentation δ w := by
  intro f sum y
  by_cases h : q = y <;> simp [flat, h, sum]

/-- Rodaro's length bound with the stronger conclusion of zero action. Zero is in
the Jacobson radical of the synchronized algebra, so the word is a radical word. -/
theorem open_problem_one (δ : A → Q → Q) (r : ℕ) (hr : 2 ≤ r)
    (gap : ∀ w : List A, 2 ≤ FormerQuotient.rank δ w → r ≤ FormerQuotient.rank δ w)
    (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x = q) :
    ∃ w : List A, w.length ≤ (Fintype.card Q - 1) * packingNumber Q r ∧
      ZeroOnAugmentation δ w := by
  obtain ⟨w, q, cost, flat⟩ := reset_packing_bound δ r hr gap sync
  exact ⟨w, cost.trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)),
    zero_on_augmentation_of_reset δ w q flat⟩

#print axioms reset_packing_bound
#print axioms open_problem_one
end Cerny67.Rodaro
