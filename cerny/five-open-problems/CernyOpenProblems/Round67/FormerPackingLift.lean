import Mathlib

/-! A fixed packing budget for r-subsets passes to smaller ground types and to larger blocks. -/

namespace Cerny67.FormerPackingLift

/-- Shrink the blocks before injecting the smaller ground set into the original one. -/
theorem transfer {Q X : Type*} [Fintype Q] [Fintype X] [DecidableEq Q] [DecidableEq X]
    (r s M : ℕ) (ground : Fintype.card X ≤ Fintype.card Q) (block : r ≤ s)
    (pack : ∀ k (T : Fin k → Finset Q), (∀ i, (T i).card = r) →
      (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) → k ≤ M)
    (k : ℕ) (T : Fin k → Finset X) (size : ∀ i, (T i).card = s)
    (small : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) : k ≤ M := by
  classical
  obtain ⟨f⟩ : Nonempty (X ↪ Q) := Function.Embedding.nonempty_iff_card_le.mpr ground
  have sub (i : Fin k) : ∃ B ⊆ T i, B.card = r :=
    Finset.exists_subset_card_eq (block.trans_eq (size i).symm)
  choose B incl eq using sub
  apply pack k (fun i ↦ (B i).map f)
  · intro i
    simpa only [Finset.card_map] using eq i
  · intro i j ne
    rw [← Finset.map_inter, Finset.card_map]
    exact (Finset.card_le_card (Finset.inter_subset_inter (incl i) (incl j))).trans (small i j ne)

end Cerny67.FormerPackingLift

#print axioms Cerny67.FormerPackingLift.transfer
