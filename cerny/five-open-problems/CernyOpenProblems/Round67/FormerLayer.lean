import CernyOpenProblems.Round67.WordAction

/-! Charge the simultaneous collapse of an entire family of indivisible images.
The tags distinguish congruence blocks even when their physical images overlap. -/
namespace Cerny67.FormerLayer
open Cerny58

variable {A Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem append_run (δ : A → Q → Q) (u v : List A) (x : Q) :
    run δ (u ++ v) x = run δ v (run δ u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih _

omit [Fintype Q] in
theorem append_image (δ : A → Q → Q) (S : Finset Q) (u v : List A) :
    imageOf δ S (u ++ v) = imageOf δ (imageOf δ S u) v := by
  simp only [imageOf, Finset.image_image, Function.comp_def]
  exact congrArg (fun g ↦ S.image g) (funext (append_run δ u v))

def Good (δ : A → Q → Q) (F : Set (Finset Q)) (v : List A) :=
  ∀ R ∈ F, (imageOf δ R v).card ≤ 1

def indist (δ : A → Q → Q) (F : Set (Finset Q)) : Setoid Q where
  r x y := ∀ v, Good δ F v → run δ v x = run δ v y
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h v hv ↦ (h v hv).symm,
    fun h g v hv ↦ (h v hv).trans (g v hv)⟩

omit [Fintype Q] in
theorem within (δ : A → Q → Q) (F : Set (Finset Q)) {R : Finset Q} (hR : R ∈ F)
    {x y : Q} (hx : x ∈ R) (hy : y ∈ R) : (indist δ F).r x y := by
  intro v hv
  exact Finset.card_le_one.mp (hv R hR) _ (Finset.mem_image_of_mem _ hx)
    _ (Finset.mem_image_of_mem _ hy)

omit [Fintype Q] in
theorem stable (δ : A → Q → Q) (F : Set (Finset Q))
    (closed : ∀ R ∈ F, ∀ a, (imageOf δ R [a]).card ≤ 1 ∨ imageOf δ R [a] ∈ F)
    (a : A) {x y : Q} (eq : (indist δ F).r x y) : (indist δ F).r (δ a x) (δ a y) := by
  intro v hv
  apply eq (a :: v)
  intro R hR
  rw [show a :: v = [a] ++ v from rfl, append_image]
  rcases closed R hR a with small | member
  · exact Finset.card_image_le.trans small
  · exact hv _ member

private theorem loss {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (S T : Finset X) (f : X → Y) (sub : T ⊆ S) (one : (T.image f).card ≤ 1) :
    (S.image f).card + T.card ≤ S.card + 1 := by
  classical
  have cover : S.image f ⊆ (S \ T).image f ∪ T.image f := by
    rintro _ h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    by_cases inside : x ∈ T
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ inside)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx, inside⟩))
  have a := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have b : ((S \ T).image f).card ≤ (S \ T).card := Finset.card_image_le
  have c := Finset.card_sdiff_add_card_eq_card sub
  omega

/-- Each successful stage costs at most M and spends at least s−1 within-block
degrees of freedom. At the end every member of F is collapsed by the same real word. -/
theorem layer (δ : A → Q → Q) (F : Set (Finset Q)) (s M : ℕ) (hs : 2 ≤ s)
    (price : ∀ R ∈ F, ∀ v : List A, 1 < (imageOf δ R v).card →
      s ≤ (imageOf δ R v).card ∧ ∃ w : List A, w.length ≤ M ∧
        (imageOf δ (imageOf δ R v) w).card ≤ 1) :
    ∃ v : List A, ∃ j : ℕ, Good δ F v ∧ v.length ≤ j * M ∧
      j * (s-1) + Nat.card (Quotient (indist δ F)) ≤ Fintype.card Q := by
  classical
  let I := Quotient (indist δ F)
  let π : Q → I := Quotient.mk _
  let : Fintype I := Fintype.ofFinite _
  let tag (v : List A) (x : Q) := (π x, run δ v x)
  let live (v : List A) := Finset.univ.image (tag v)
  have allTags (v : List A) : (live v).image Prod.fst = (Finset.univ : Finset I) := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨x, rfl⟩ := Quotient.exists_rep i
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem (tag v) (Finset.mem_univ x))
  have lower (v : List A) : Nat.card I ≤ (live v).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← allTags v]
    exact Finset.card_image_le
  have drop (v : List A) (bad : ¬ Good δ F v) :
      ∃ w : List A, w.length ≤ M ∧ (live (v++w)).card + (s-1) ≤ (live v).card := by
    simp only [Good, not_forall, not_le] at bad
    obtain ⟨R, hR, large⟩ := bad
    obtain ⟨sz, w, hw, one⟩ := price R hR v large
    have non : R.Nonempty := by
      have c : (imageOf δ R v).card ≤ R.card := Finset.card_image_le
      exact Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := non
    let base := π x₀
    let T := (imageOf δ R v).image (fun y ↦ (base, y))
    let advance : I × Q → I × Q := fun t ↦ (t.1, run δ w t.2)
    have sub : T ⊆ live v := by
      rintro _ h
      obtain ⟨_, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have same : base = π x := Quotient.sound (within δ F hR hx₀ hx)
      rw [same]
      exact Finset.mem_image_of_mem (tag v) (Finset.mem_univ x)
    have tsz : T.card = (imageOf δ R v).card := by
      apply Finset.card_image_of_injective
      exact fun _ _ h ↦ congrArg Prod.snd h
    have next : (live v).image advance = live (v++w) := by
      simp only [live, tag, Finset.image_image, advance, Function.comp_def, append_run]
    have toOne : (T.image advance).card ≤ 1 := by
      have equals : T.image advance =
          (imageOf δ (imageOf δ R v) w).image (fun y ↦ (base, y)) := by
        simp only [T, advance, imageOf, Finset.image_image, Function.comp_def]
      rw [equals]
      exact Finset.card_image_le.trans one
    have cut := loss (live v) T advance sub toOne
    rw [next, tsz] at cut
    exact ⟨w, hw, by omega⟩
  have finish (k : ℕ) : ∀ v : List A, (live v).card = k →
      ∃ w : List A, ∃ j : ℕ, Good δ F (v++w) ∧ w.length ≤ j*M ∧
        j*(s-1) + Nat.card I ≤ k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hk
      by_cases hit : Good δ F v
      · exact ⟨[], 0, by simpa using hit, by simp, by simpa [hk] using lower v⟩
      obtain ⟨w, cost, decrease⟩ := drop v hit
      have lt : (live (v++w)).card < k := by omega
      obtain ⟨u, j, done, len, count⟩ := ih _ lt (v++w) rfl
      refine ⟨w++u, j+1, by simpa only [List.append_assoc] using done, ?_, ?_⟩
      · rw [List.length_append, Nat.add_mul, one_mul]
        omega
      · rw [Nat.add_mul, one_mul]
        omega
  obtain ⟨v, j, done, len, count⟩ := finish _ [] rfl
  have initial : (live []).card ≤ Fintype.card Q := by
    simpa only [Finset.card_univ] using (Finset.card_image_le : (live []).card ≤ Finset.univ.card)
  exact ⟨v, j, by simpa using done, len, count.trans initial⟩

#print axioms stable
#print axioms layer
end Cerny67.FormerLayer
