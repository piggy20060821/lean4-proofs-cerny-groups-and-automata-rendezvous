import Mathlib

/-! A full finite counterexample to uniqueness of a smallest sink automaton with
a prescribed reset language. The size lower bound applies to all finite tables. -/
namespace Cerny98.MinimumSinkWitness

def table (variant key : Bool) : Fin 3 → Fin 3 :=
  if key then (if variant then ![0,1,1] else ![0,1,0]) else ![0,0,1]

def run {Q : Type*} (δ : Bool → Q → Q) (w : List Bool) (x : Q) : Q :=
  w.foldl (fun y a ↦ δ a y) x

def resets {Q : Type*} (δ : Bool → Q → Q) (w : List Bool) : Prop :=
  ∀ x y, run δ w x = run δ w y

def target (w : List Bool) : Prop := ∃ a u, w = a :: u ∧ false ∈ u

theorem sink (v a : Bool) : table v a 0 = 0 := by decide +revert

private theorem run_zero (v : Bool) (w : List Bool) : run (table v) w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons a l ih => simpa only [run, List.foldl_cons, sink] using ih

private theorem run_one (v : Bool) (w : List Bool) :
    run (table v) w 1 = if false ∈ w then 0 else 1 := by
  induction w with
  | nil => simp [run]
  | cons a l ih =>
    cases a
    · have step : table v false 1 = 0 := by cases v <;> decide
      simpa only [run, List.foldl_cons, step, List.mem_cons, true_or, ite_true] using run_zero v l
    · have step : table v true 1 = 1 := by cases v <;> decide
      simpa [run, step] using ih

/-- Both machines synchronize exactly the words having an a after their first key. -/
theorem language (v : Bool) (w : List Bool) : resets (table v) w ↔ target w := by
  cases w with
  | nil =>
    constructor
    · intro h
      have e := h 0 1
      exact (by decide : (0 : Fin 3) ≠ 1) e |>.elim
    · rintro ⟨a, u, h, _⟩
      contradiction
  | cons a u =>
    have mid (x : Fin 3) : table v a x = 0 ∨ table v a x = 1 := by
      decide +revert
    have attains : ∃ x, table v a x = 1 := by decide +revert
    change (∀ x y, run (table v) u (table v a x) = run (table v) u (table v a y)) ↔ _
    have th : target (a :: u) ↔ false ∈ u := by simp [target]
    rw [th]
    constructor
    · intro h
      obtain ⟨x,hx⟩ := attains
      have same := h 0 x
      rw [sink, hx, run_zero, run_one] at same
      by_contra missing
      simp [missing] at same
    · intro has x y
      rcases mid x with hx | hx <;> rcases mid y with hy | hy <;>
        simp [hx,hy,run_zero,run_one,has]

/-- A nonconstant transformation with constant square needs at least three states. -/
theorem three_needed {Q : Type*} [Fintype Q] (f : Q → Q)
    (nonconstant : ¬∀ x y, f x = f y) (constant_square : ∀ x y, f (f x) = f (f y)) :
    3 ≤ Fintype.card Q := by
  classical
  push Not at nonconstant
  obtain ⟨u,v,ne⟩ := nonconstant
  let c := f (f u)
  have fc : f c = c := constant_square (f u) u
  have witness : ∃ x, f x ≠ c := by
    by_contra! none
    exact ne ((none u).trans (none v).symm)
  obtain ⟨x,hx⟩ := witness
  have xc : x ≠ c := fun eq ↦ hx (eq ▸ fc)
  have nx : x ≠ f x := by
    intro eq
    apply hx
    calc
      f x = f (f x) := congrArg f eq
      _ = c := constant_square x u
  have upper := Finset.card_le_univ ({x, f x, c} : Finset Q)
  simpa [Finset.card_insert_of_notMem, nx, xc, hx] using upper

theorem lower_bound {Q : Type*} [Fintype Q] (δ : Bool → Q → Q)
    (same : ∀ w, resets δ w ↔ target w) : 3 ≤ Fintype.card Q := by
  apply three_needed (δ false)
  · intro hc
    have h := (same [false]).mp hc
    simp [target] at h
  · apply (same [false,false]).mpr
    simp [target]

/-- No bijection preserving both labelled letters exists. -/
theorem nonisomorphic :
    ¬∃ f : Fin 3 → Fin 3, Function.Injective f ∧
      ∀ a x, f (table false a x) = table true a (f x) := by decide

/-- One independent witness contains the tables, both minimum sizes, and inequivalence. -/
theorem counterexample :
    (∀ v a, table v a 0 = 0) ∧ (∀ v w, resets (table v) w ↔ target w) ∧
    (∀ (Q : Type) [Fintype Q] (δ : Bool → Q → Q),
      (∀ w, resets δ w ↔ target w) → 3 ≤ Fintype.card Q) ∧
    ¬∃ f : Fin 3 → Fin 3, Function.Injective f ∧
      ∀ a x, f (table false a x) = table true a (f x) :=
  ⟨sink, language, fun _ _ δ ↦ lower_bound δ, nonisomorphic⟩

#print axioms counterexample
end Cerny98.MinimumSinkWitness
