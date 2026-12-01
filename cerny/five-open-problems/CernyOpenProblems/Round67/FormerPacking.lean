import CernyOpenProblems.Round67.WordAction

/-! Two distinct proper prefix images of a shortest merger of a minimum
non-singleton image have at most one common state. -/

namespace Cerny67.FormerPacking

open Cerny58

variable {Q A : Type*} [DecidableEq Q]

omit [DecidableEq Q] in
private theorem run_cat (δ : A → Q → Q) (v u : List A) (q : Q) :
    run δ (v ++ u) q = run δ u (run δ v q) := by
  induction v generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem image_cat (δ : A → Q → Q) (S : Finset Q) (v u : List A) :
    imageOf δ S (v ++ u) = imageOf δ (imageOf δ S v) u := by
  simp only [imageOf, Finset.image_image, Function.comp_def]
  exact congrArg (fun f ↦ S.image f) (funext (run_cat δ v u))

/-- From a minimum non-singleton image, each proper cut of a shortest merger
occupies a different block of a two-packing. -/
theorem short_suffix (δ : A → Q → Q) (S : Finset Q) (r M : ℕ)
    (_hr : 2 ≤ r) (hsize : S.card = r)
    (gap : ∀ w, (imageOf δ S w).card ≤ 1 ∨ r ≤ (imageOf δ S w).card)
    (sync : ∃ w, (imageOf δ S w).card ≤ 1)
    (pack : ∀ k (T : Fin k → Finset Q), (∀ i, (T i).card = r) →
      (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) → k ≤ M) :
    ∃ w : List A, w.length ≤ M ∧ (imageOf δ S w).card ≤ 1 := by
  classical
  let P (l : ℕ) := ∃ w : List A, w.length = l ∧ (imageOf δ S w).card ≤ 1
  have ex : ∃ l, P l := by
    obtain ⟨w,hw⟩ := sync
    exact ⟨_,w,rfl,hw⟩
  obtain ⟨w,hw,last⟩ := Nat.find_spec ex
  have long (u : List A) (short : u.length < w.length) :
      r ≤ (imageOf δ S u).card := by
    obtain small | large := gap u
    · exact False.elim ((Nat.find_min ex (short.trans_eq hw)) ⟨u,rfl,small⟩)
    · exact large
  let T (i : Fin w.length) := imageOf δ S (w.take i)
  have size (i : Fin w.length) : (T i).card = r := by
    apply le_antisymm (Finset.card_image_le.trans_eq hsize)
    apply long
    simp [i.isLt]
  have cut (i j : Fin w.length) (hij : i < j) : (T i ∩ T j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxi,hxj⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyi,hyj⟩ := Finset.mem_inter.mp hy
    have short : (w.take i ++ w.drop j).length < w.length := by
      have h₁ := i.isLt
      have h₂ := j.isLt
      change i.val < j.val at hij
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have lb := long _ short
    rw [image_cat] at lb
    have eqcard : ((T i).image (run δ (w.drop j))).card = (T i).card :=
      le_antisymm Finset.card_image_le ((size i).trans_le lb)
    apply Finset.injOn_of_card_image_eq eqcard hxi hyi
    have endsize : (imageOf δ (T j) (w.drop j)).card ≤ 1 := by
      change (imageOf δ (imageOf δ S (w.take j)) (w.drop j)).card ≤ 1
      rwa [← image_cat, List.take_append_drop]
    exact Finset.card_le_one.mp endsize _ (Finset.mem_image_of_mem _ hxj) _
      (Finset.mem_image_of_mem _ hyj)
  refine ⟨w,pack _ T size ?_,last⟩
  intro i j h
  obtain h | h := lt_or_gt_of_ne h
  · exact cut i j h
  · simpa only [Finset.inter_comm] using cut j i h

/-- Applied to a real prefix and a gap in the ranks of real full-machine words. -/
theorem from_prefix [Fintype Q] (δ : A → Q → Q) (p : List A) (r M : ℕ)
    (hr : 2 ≤ r) (hsize : (imageOf δ Finset.univ p).card = r)
    (gap : ∀ w, (imageOf δ Finset.univ w).card ≤ 1 ∨ r ≤ (imageOf δ Finset.univ w).card)
    (sync : ∃ w, (imageOf δ Finset.univ w).card ≤ 1)
    (pack : ∀ k (T : Fin k → Finset Q), (∀ i, (T i).card = r) →
      (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) → k ≤ M) :
    ∃ w : List A, w.length ≤ M ∧ (imageOf δ (imageOf δ Finset.univ p) w).card ≤ 1 := by
  apply short_suffix δ _ r M hr hsize _ _ pack
  · intro u
    simpa only [image_cat] using gap (p ++ u)
  · obtain ⟨z,hz⟩ := sync
    refine ⟨z, (Finset.card_le_card (Finset.image_subset_image ?_)).trans hz⟩
    exact Finset.subset_univ _

/-- Count unordered pairs in the blocks of a two-packing. -/
theorem count_pairs [Fintype Q] (k r : ℕ) (T : Fin k → Finset Q)
    (size : ∀ i, (T i).card = r)
    (small : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) :
    k * r.choose 2 ≤ (Fintype.card Q).choose 2 := by
  classical
  let blocks (i : Fin k) := (T i).powersetCard 2
  have disj : (Set.univ : Set (Fin k)).PairwiseDisjoint blocks := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro B hi hj
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hi
    have sub := (Finset.mem_powersetCard.mp hj).1
    have le := Finset.card_le_card (Finset.subset_inter hs sub)
    have := small i j hij
    omega
  have sub : Finset.univ.biUnion blocks ⊆ (Finset.univ : Finset Q).powersetCard 2 := by
    intro B h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hi).2⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_biUnion (by simpa using disj)] at h
  simpa [blocks, Finset.card_powersetCard, size] using h

/-- The binomial ratio is one computable choice of packing budget. -/
theorem pair_budget [Fintype Q] (r : ℕ) (hr : 2 ≤ r) (k : ℕ) (T : Fin k → Finset Q)
    (size : ∀ i, (T i).card = r)
    (small : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) :
    k ≤ (Fintype.card Q).choose 2 / r.choose 2 := by
  exact (Nat.le_div_iff_mul_le (Nat.choose_pos hr)).mpr (count_pairs k r T size small)

end Cerny67.FormerPacking

#print axioms Cerny67.FormerPacking.short_suffix
#print axioms Cerny67.FormerPacking.from_prefix

#print axioms Cerny67.FormerPacking.pair_budget
