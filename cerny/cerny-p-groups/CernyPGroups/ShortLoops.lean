import CernyPGroups.Redistribution

/-! A finite presentation of synchronizing return transformations on a quotient block.
The state-dependent decoder is used only for testing; each chosen operation on the block
is realized by the same genuine return word for all its states. -/

namespace Cerny59.ShortLoops
open LivePairs53 (run)
open Cerny57.RelativeCut (run_append)
open Cerny57.Redistribution (count short_redistribution)

variable {Q A I : Type} [Fintype Q] [DecidableEq Q]

/-- Any decoder back to a synchronizable r-set has a short actual predecessor
which identifies two of its points after decoding. -/
theorem decoder_collision (δ : A → Q → Q) (T : Finset Q) (f : Q → ↥T)
    (large : 1 < T.card) (sync : ∃ w : List A, ∃ q, ∀ x ∈ T, run δ w x = q) :
    ∃ u : List A, u.length ≤ Fintype.card Q - T.card + 1 ∧
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ f (run δ u x) = f (run δ u y) := by
  classical
  by_cases inj : Set.InjOn f T
  · have allT : Function.Surjective (fun i : T ↦ f i.val) :=
      Finite.surjective_of_injective (fun i j he ↦ Subtype.ext (inj i.property j.property he))
    have onto : Function.Surjective f := by
      intro i
      obtain ⟨j, hj⟩ := allT i
      exact ⟨j.val, hj⟩
    have multiple : ∃ x ∈ T, ∃ y ∈ T, f x ≠ f y := by
      obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp large
      exact ⟨x, hx, y, hy, fun he ↦ hne (inj hx hy he)⟩
    obtain ⟨u, i, hu, up⟩ := short_redistribution δ T f onto multiple sync
    obtain ⟨j, hj⟩ := allT i
    have pos : 0 < count T f i := Finset.card_pos.mpr
      ⟨j.val, Finset.mem_filter.mpr ⟨j.property, hj⟩⟩
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp
      (show 1 < (T.filter fun q ↦ (f ∘ run δ u) q = i).card by change 1 < count T _ i; omega)
    obtain ⟨hx, ex⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, ey⟩ := Finset.mem_filter.mp hy
    exact ⟨u, by simpa using hu, x, hx, y, hy, hne, ex.trans ey.symm⟩
  · unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨x, hx, y, hy, eq, hne⟩ := inj
    exact ⟨[], by simp, x, hx, y, hy, hne, eq⟩

/-- Candidate prefix of a generator, priced solely in the mother's input alphabet. -/
abbrev Key (A : Type) (n : ℕ) := {u : List A // u.length ≤ n-1}

/-- The generator's full word, including the designated return from the reached block. -/
def literal (τ : A → I → I) (base : I) (ret : I → List A) {n : ℕ} (k : Key A n) :=
  k.val ++ ret (run τ k.val base)

/-- Substitute all the actual input words. -/
def expand (τ : A → I → I) (base : I) (ret : I → List A) {n : ℕ} (z : List (Key A n)) :=
  z.flatMap (literal τ base ret)

omit [Fintype Q] [DecidableEq Q] in
private theorem quotient_run (δ : A → Q → Q) (τ : A → I → I) (π : Q → I)
    (morph : ∀ a x, π (δ a x) = τ a (π x)) (u : List A) (x : Q) :
    π (run δ u x) = run τ u (π x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => change π (run δ u (δ a x)) = run τ u (τ a (π x)); rw [ih, morph]

omit [Fintype Q] in
/-- Assemble local decoder collisions into a finite product of allowed real returns. -/
theorem assemble_returns (δ : A → Q → Q) (τ : A → I → I) (π : Q → I)
    (morph : ∀ a x, π (δ a x) = τ a (π x)) (base : I) (B : Finset Q)
    (fiber : ∀ x, x ∈ B ↔ π x = base) (nonempty : B.Nonempty) (ret : I → List A)
    (returns : ∀ x, run δ (ret (π x)) x ∈ B)
    (level : ℕ) (shorten : ∀ (T : Finset Q), T ⊆ B → 1 < T.card →
      ∀ f : Q → ↥T, ∃ u : List A, u.length ≤ level-1 ∧ ∃ x ∈ T, ∃ y ∈ T,
        x ≠ y ∧ f (run δ u x) = f (run δ u y)) :
    ∃ z : List (Key A level), ∃ q ∈ B,
      ∀ x ∈ B, run δ (expand τ base ret z) x = q := by
  classical
  let n := level
  let W := List (Key A n)
  let word (z : W) := expand τ base ret z
  let image (z : W) := B.image (run δ (word z))
  have endblock (u : List A) (q : Q) (hq : q ∈ B) :
      π (run δ u q) = run τ u base := by rw [quotient_run δ τ π morph, (fiber q).1 hq]
  have stays (z : W) (x : Q) (hx : x ∈ B) : run δ (word z) x ∈ B := by
    induction z generalizing x with
    | nil => exact hx
    | cons k rest ih =>
      change run δ (literal τ base ret k ++ word rest) x ∈ B
      rw [run_append, literal, run_append, ← endblock _ x hx]
      exact ih _ (returns _)
  let ranks (m : ℕ) := ∃ z : W, (image z).card = m
  have existsRank : ∃ m, ranks m := ⟨(image []).card, [], rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec existsRank
  let T := image z
  have pos : T.Nonempty := nonempty.image _
  have bound : T.card ≤ 1 := by
    by_contra! large
    have subB {x : Q} (hx : x ∈ T) : x ∈ B := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact stays _ _ hq
    let f (x : Q) : ↥T :=
      ⟨run δ (word z) (run δ (ret (π x)) x), Finset.mem_image_of_mem _ (returns x)⟩
    obtain ⟨u, hu, x, hx, y, hy, ne, eq⟩ := shorten T (fun _ h ↦ subB h) large f
    let key : Key A n := ⟨u, hu⟩
    let g := run δ (literal τ base ret key ++ word z)
    have fit (q : Q) (inT : q ∈ T) : g q = (f (run δ u q)).val := by
      dsimp only [g, literal, key, f]
      rw [run_append, run_append, endblock u q (subB inT)]
    have shrink : (T.image g).card < T.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro eqCard
      apply ne
      apply Finset.injOn_of_card_image_eq eqCard hx hy
      rw [fit x hx, fit y hy]
      exact congrArg Subtype.val eq
    have eqIm : image (z ++ key :: z) = T.image g := by
      dsimp only [image, T, word, expand, g]
      rw [List.flatMap_append, List.flatMap_cons, Finset.image_image]
      exact congrArg (fun f ↦ B.image f) (funext (run_append δ _ _))
    have contradiction := Nat.find_min' existsRank
      (show ranks (T.image g).card from ⟨z ++ key :: z, congrArg Finset.card eqIm⟩)
    change T.card = Nat.find existsRank at hz
    omega
  obtain ⟨q, hq⟩ := pos
  have inB : q ∈ B := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact stays _ _ hx
  exact ⟨z, q, inB, fun x hx ↦ Finset.card_le_one.mp bound _ (Finset.mem_image_of_mem _ hx) q hq⟩

/-- A synchronizable quotient fibre is reset by concatenations of the explicit
generators prefix ++ ret(reached block), with prefix length at most n−1.
Only the designated returns from actually occurring blocks need work. -/
theorem synchronize_returns (δ : A → Q → Q) (τ : A → I → I) (π : Q → I)
    (morph : ∀ a x, π (δ a x) = τ a (π x)) (base : I) (B : Finset Q)
    (fiber : ∀ x, x ∈ B ↔ π x = base) (nonempty : B.Nonempty) (ret : I → List A)
    (returns : ∀ x, run δ (ret (π x)) x ∈ B)
    (sync : ∃ w : List A, ∃ q, ∀ x ∈ B, run δ w x = q) :
    ∃ z : List (Key A (Fintype.card Q)), ∃ q ∈ B,
      ∀ x ∈ B, run δ (expand τ base ret z) x = q := by
  apply assemble_returns δ τ π morph base B fiber nonempty ret returns
  intro T subB large f
  obtain ⟨w, q, hw⟩ := sync
  obtain ⟨u, hu, coll⟩ := decoder_collision δ T f large ⟨w, q, fun x h ↦ hw x (subB h)⟩
  have bound := Finset.card_le_univ T
  exact ⟨u, by omega, coll⟩

end Cerny59.ShortLoops
#print axioms Cerny59.ShortLoops.decoder_collision
#print axioms Cerny59.ShortLoops.synchronize_returns
