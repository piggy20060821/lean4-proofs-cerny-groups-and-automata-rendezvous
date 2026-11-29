import CernyPGroups.AnchorCoordinates
import CernyPGroups.PencilExtension
import CernyPGroups.LivePairs
import CernyPGroups.RelativeCut

/-! Physical finite-state realization of the matrix pencil on functions modulo constants. -/
namespace Cerny64.PhysicalPencil
open Matrix Polynomial
open Cerny64.Anchor
open LivePairs53 (run)
open scoped BigOperators
variable {Q A : Type} [Fintype Q] [DecidableEq Q]

def mass (z x : Q) : J z → ℚ := fun j ↦ if x = j.val then 1 else 0

theorem mass_read (z x : Q) (v : Q → ℚ) : mass z x ⬝ᵥ anchor z v = v x - v z := by
  classical
  by_cases h : x = z
  · subst x
    have zero : mass z z = 0 := funext fun j ↦ by simp [mass, Ne.symm j.property]
    simp [zero]
  · let point : J z := ⟨x, h⟩
    have eq (j : J z) : x = j.val ↔ j = point := by
      constructor
      · intro e
        exact Subtype.ext e.symm
      · rintro rfl
        rfl
    simp [dotProduct, mass, eq, ite_mul, anchor, point]

theorem red_read (z : Q) (f : Q → Q) (v : Q → ℚ) :
    red z f *ᵥ anchor z v = anchor z (v ∘ f) := by
  funext i
  change (mass z (f i) - mass z (f z)) ⬝ᵥ anchor z v = v (f i) - v (f z)
  rw [sub_dotProduct, mass_read, mass_read]
  ring

theorem word_read (δ : A → Q → Q) (z : Q) (w : List A) (v : Q → ℚ) :
    (w.map (fun b ↦ red z (δ b))).prod *ᵥ anchor z v = anchor z (v ∘ run δ w) := by
  induction w with
  | nil => simp [run,Function.comp_def]
  | cons b u ih =>
    simp only [List.map_cons,List.prod_cons,← mulVec_mulVec,ih,red_read]
    rfl

def count (δ : A → Q → Q) (I : Finset Q) (v : Q → ℚ) (w : List A) : ℚ :=
  ∑ q ∈ I, v (run δ w q)

def changeRow (z : Q) (f : Q → Q) (I : Finset Q) : J z → ℚ :=
  ∑ q ∈ I, (mass z (f q) - mass z q)

theorem actual_difference (δ : A → Q → Q) (z : Q) (I : Finset Q) (v : Q → ℚ)
    (b : A) (u : List A) :
    changeRow z (δ b) I ⬝ᵥ ((u.map (fun a ↦ red z (δ a))).prod *ᵥ anchor z v) =
      count δ I v (b::u) - count δ I v u := by
  rw [word_read,changeRow,sum_dotProduct]
  simp only [sub_dotProduct,mass_read,Function.comp_apply]
  simp only [count,run,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem card_anchor (z : Q) : Fintype.card (J z) + 1 = Fintype.card Q := by
  rw [Fintype.card_subtype_compl]
  simp
  have := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨z⟩)
  omega

/-- A physical readout escapes within n actual letters. No alphabet operation is simulated. -/
theorem short_physical [Fintype A] [DecidableEq A] (δ : A → Q → Q) (a : A) (z : Q)
    (I : Finset Q) (v : Q → ℚ) (t m : ℕ) (hm : 0 < m) (size : Fintype.card Q = t+m)
    (shape : ∀ j ≤ Fintype.card (J z), (red z (δ a)).charpoly.coeff j =
      if t ≤ j then 1 else 0)
    (left : ∀u, count δ I v (a::u) = count δ I v u)
    (right : ∀u, count δ I v (u ++ List.replicate m a) = count δ I v u)
    (escape : ∃w, count δ I v [] < count δ I v w) :
    ∃ w, w.length ≤ Fintype.card Q ∧ count δ I v [] < count δ I v w := by
  rw [← card_anchor z]
  exact Cerny56.Pencil.short_extension _ a _ (anchor z v) _ (actual_difference δ z I v)
    t m hm ((card_anchor z).trans size) shape left right escape

end Cerny64.PhysicalPencil
#print axioms Cerny64.PhysicalPencil.short_physical
