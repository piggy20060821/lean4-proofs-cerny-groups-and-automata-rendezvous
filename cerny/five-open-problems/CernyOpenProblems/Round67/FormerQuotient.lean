import CernyOpenProblems.Round67.WordAction

/-! Physical fixed-suffix observations, their deterministic quotient, and
inheritance of the minimum nonconstant word rank. -/
namespace Cerny67.FormerQuotient
open Cerny58
variable {Q A : Type*}

/-- Two states agree after every intervening word and the same fixed suffix v. -/
def eta (δ : A → Q → Q) (v : List A) : Setoid Q where
  r x y := ∀ u : List A, run δ (u++v) x=run δ (u++v) y
  iseqv := ⟨fun _ _ ↦ rfl,fun h u ↦ (h u).symm,fun h g u ↦ (h u).trans (g u)⟩

abbrev State (δ : A → Q → Q) (v : List A) := Quotient (eta δ v)

def project (δ : A → Q → Q) (v : List A) (x : Q) : State δ v :=
  Quotient.mk _ x

theorem project_surjective (δ : A → Q → Q) (v : List A) :
    Function.Surjective (project δ v) := Quotient.mk_surjective

def step (δ : A → Q → Q) (v : List A) (a : A) : State δ v → State δ v :=
  Quotient.map (δ a) (by
    intro x y same u
    exact same (a::u))

theorem project_run (δ : A → Q → Q) (v w : List A) (x : Q) :
    project δ v (run δ w x) = run (step δ v) w (project δ v x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (δ a x)

private theorem append (δ : A → Q → Q) (u v : List A) (x : Q) :
    run δ (u++v) x=run δ v (run δ u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (δ a x)

/-- Decode a quotient state with any specified genuine future u and final suffix v. -/
def decode (δ : A → Q → Q) (v u : List A) : State δ v → Q :=
  Quotient.lift (run δ (u++v)) (fun _ _ h ↦ h u)

theorem readout (δ : A → Q → Q) (v w u : List A) (x : Q) :
    decode δ v u (run (step δ v) w (project δ v x)) = run δ (w++(u++v)) x := by
  rw [←project_run,append]
  rfl

theorem lift_reset (δ : A → Q → Q) (v u : List A) (c : State δ v)
    (reset : ∀ x,run (step δ v) u x=c) :
    ∃ q,∀ x,run δ (u++v) x=q := by
  refine ⟨decode δ v [] c,?_⟩
  intro x
  have h := readout δ v u [] x
  rw [reset] at h
  exact h.symm

theorem project_reset (δ : A → Q → Q) (v u : List A) (q : Q)
    (reset : ∀ x,run δ u x=q) : ∀ c,run (step δ v) u c=project δ v q := by
  intro c
  obtain ⟨x,rfl⟩ := project_surjective δ v c
  rw [←project_run,reset]

/-- Any stable equivalence whose individual blocks are collapsed by v is refined
by the same-state test for every word preceding v. -/
theorem stable_refines (δ : A → Q → Q) (v : List A) (D : Setoid Q)
    (stable : ∀ a x y,D.r x y → D.r (δ a x) (δ a y))
    (flat : ∀ x y,D.r x y → run δ v x=run δ v y) : D ≤ eta δ v := by
  have keep (w : List A) (x y : Q) (same : D.r x y) : D.r (run δ w x) (run δ w y) := by
    induction w generalizing x y with
    | nil => exact same
    | cons a w ih => exact ih _ _ (stable a x y same)
  intro x y same u
  rw [append,append]
  exact flat _ _ (keep u x y same)

noncomputable instance stateFintype [Fintype Q] (δ : A → Q → Q) (v : List A) :
    Fintype (State δ v) := Fintype.ofFinite _
noncomputable instance stateDecidableEq (δ : A → Q → Q) (v : List A) :
    DecidableEq (State δ v) := Classical.decEq _

theorem size_le [Fintype Q] (δ : A → Q → Q) (v : List A) (D : Setoid Q)
    (stable : ∀ a x y,D.r x y → D.r (δ a x) (δ a y))
    (flat : ∀ x y,D.r x y → run δ v x=run δ v y) :
    Fintype.card (State δ v) ≤ Nat.card (Quotient D) := by
  classical
  let : Fintype (Quotient D) := Fintype.ofFinite _
  let f : Quotient D → State δ v :=
    Quotient.map id (fun {_ _} h ↦ stable_refines δ v D stable flat h)
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_surjective f
  intro c
  obtain ⟨x,rfl⟩ := project_surjective δ v c
  exact ⟨Quotient.mk _ x,rfl⟩

/-- This rank always counts the actual whole-state image of a literal word. -/
abbrev rank {X : Type*} [Fintype X] [DecidableEq X] (δ : A → X → X) (w : List A) :=
  (imageOf δ Finset.univ w).card

variable [Fintype Q] [DecidableEq Q]

theorem image_after (δ : A → Q → Q) (v w u : List A) :
    imageOf δ Finset.univ (w++(u++v)) =
      (imageOf (step δ v) Finset.univ w).image (decode δ v u) := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (project δ v x)),
      readout δ v w u x⟩
  · intro h
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨x,rfl⟩ := project_surjective δ v d
    rw [readout]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- Every nonconstant quotient word admits a physical continuation ending with v
whose physical rank lies between two and the rank of that quotient word. -/
theorem witness_between (δ : A → Q → Q) (v w : List A)
    (nonconstant : 2≤rank (step δ v) w) :
    ∃ u : List A, 2≤rank δ (w++(u++v)) ∧ rank δ (w++(u++v))≤rank (step δ v) w := by
  classical
  obtain ⟨cx,hc,cy,hd,ne⟩ := Finset.one_lt_card.mp nonconstant
  obtain ⟨sx,_,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨sy,_,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨x,rfl⟩ := project_surjective δ v sx
  obtain ⟨y,rfl⟩ := project_surjective δ v sy
  rw [←project_run,←project_run] at ne
  have distinct : ¬∀ u : List A,
      run δ (u++v) (run δ w x)=run δ (u++v) (run δ w y) := fun all ↦ ne (Quotient.sound all)
  obtain ⟨u,hu⟩ := Classical.not_forall.mp distinct
  refine ⟨u,?_,?_⟩
  · apply Finset.one_lt_card.mpr
    refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ x),_,
      Finset.mem_image_of_mem _ (Finset.mem_univ y),?_⟩
    simpa only [append δ w (u++v)] using hu
  · unfold rank
    rw [image_after]
    exact Finset.card_image_le

theorem quotient_former (δ : A → Q → Q) (v : List A) (r : ℕ)
    (mother : ∀ w : List A,2≤rank δ w → r≤rank δ w) :
    ∀ w : List A,2≤rank (step δ v) w → r≤rank (step δ v) w := by
  intro w hw
  obtain ⟨u,two,upper⟩ := witness_between δ v w hw
  exact (mother _ two).trans upper

end Cerny67.FormerQuotient
#print axioms Cerny67.FormerQuotient.project_run
#print axioms Cerny67.FormerQuotient.lift_reset
#print axioms Cerny67.FormerQuotient.project_reset
#print axioms Cerny67.FormerQuotient.stable_refines
#print axioms Cerny67.FormerQuotient.size_le
#print axioms Cerny67.FormerQuotient.image_after
#print axioms Cerny67.FormerQuotient.witness_between
#print axioms Cerny67.FormerQuotient.quotient_former
