import Mathlib

namespace CernyOpenProblems.Round17

def run (step : A → Q → Q) : List A → Q → Q
  | [], x => x
  | a :: w, x => run step w (step a x)

theorem run_append (step : A → Q → Q) (u v : List A) (x : Q) :
    run step (u ++ v) x = run step v (run step u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (step a x)

def Stable (step : A → Q → Q) (s : Setoid Q) : Prop :=
  ∀ a x y, s.r x y → s.r (step a x) (step a y)

theorem stable_run {step : A → Q → Q} {s : Setoid Q} (h : Stable step s)
    (w : List A) {x y : Q} (hxy : s.r x y) : s.r (run step w x) (run step w y) := by
  induction w generalizing x y with
  | nil => exact hxy
  | cons a w ih => exact ih (h a x y hxy)

def StronglyConnected (step : A → Q → Q) : Prop :=
  ∀ x y, ∃ w, run step w x = y

def Reset (step : A → Q → Q) (w : List A) : Prop :=
  ∀ x y, run step w x = run step w y

def Simple (step : A → Q → Q) : Prop :=
  ∀ s : Setoid Q, Stable step s →
    (∀ x y, s.r x y → x = y) ∨ (∀ x y, s.r x y)

def QuasiSimple (step : A → Q → Q) : Prop :=
  ∃ s : Setoid Q, Stable step s ∧ (∃ x y, x ≠ y ∧ s.r x y) ∧
    (∃ x y, ¬ s.r x y) ∧
    (∀ t : Setoid Q, Stable step t → (∃ x y, x ≠ y ∧ t.r x y) →
      ∀ x y, s.r x y → t.r x y) ∧
    (∀ w, (∀ x y, s.r x y → run step w x = run step w y) → Reset step w)

end CernyOpenProblems.Round17
