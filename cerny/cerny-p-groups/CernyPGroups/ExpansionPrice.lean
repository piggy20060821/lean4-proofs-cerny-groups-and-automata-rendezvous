import CernyPGroups.PhysicalBudget
import CernyPGroups.SinkSquare

/-! Literal costs of inverse expansion on the full state set, and of reaching
a closed synchronizing core from outside it. -/
namespace Cerny70.ExpansionPrice

open LivePairs53 (run)
open Cerny57.RelativeCut (run_append)
variable {Q A : Type} [Fintype Q] [DecidableEq Q]

/-- A real synchronizing word ensures the initial one-letter collision.
Every subsequent inverse extension costs at most n. -/
theorem square (δ : A → Q → Q) (large : 2 ≤ Fintype.card Q)
    (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x = q)
    (extend : ∀ S : Finset Q, 0 < S.card → S.card < Fintype.card Q →
      ∃ u : List A, u.length ≤ Fintype.card Q ∧
        S.card < (Finset.univ.filter fun x ↦ run δ u x ∈ S).card) :
    ∃ w : List A, ∃ q, w.length ≤ (Fintype.card Q - 1)^2 ∧ ∀ x, run δ w x = q := by
  obtain ⟨v,z,hv⟩ := sync
  obtain ⟨w,⟨q,hit⟩,price⟩ := Cerny64.PhysicalBudget.physical_square δ Finset.univ []
    (by rw [Finset.card_univ]; omega) (by simp) (by simp) ⟨v,z,fun x _ ↦ hv x⟩ (fun S _ pos short ↦ by
      obtain ⟨u,len,gain⟩ := extend S pos (by simpa using short)
      exact ⟨u,len,by simpa [Cerny63.FixedReturn.pre] using gain⟩)
  exact ⟨w,q,price,hit⟩

omit [Fintype Q] [DecidableEq Q] in
private theorem stays (δ : A → Q → Q) (C : Finset Q)
    (closed : ∀ a x, x ∈ C → δ a x ∈ C) (u : List A) {x : Q} (hx : x ∈ C) :
    run δ u x ∈ C := by
  induction u generalizing x with
  | nil => exact hx
  | cons a u ih => exact ih (closed a x hx)

omit [DecidableEq Q] in
/-- The set of all actual reset endpoints is closed, nonempty, and strongly
connected using literal words. Every nonempty closed subset contains it. -/
theorem endpoint_core (δ : A → Q → Q) (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x=q) :
    ∃ C : Finset Q, C.Nonempty ∧
      (∀ q, q ∈ C ↔ ∃ w : List A, ∀ x, run δ w x=q) ∧
      (∀ a x, x ∈ C → δ a x ∈ C) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∃ w : List A, run δ w x=y) ∧
      (∀ D : Finset Q, D.Nonempty → (∀ a x, x ∈ D → δ a x ∈ D) → C ⊆ D) := by
  classical
  let C := Finset.univ.filter (fun q ↦ ∃ w : List A, ∀ x, run δ w x=q)
  have mem (q : Q) : q ∈ C ↔ ∃ w : List A, ∀ x, run δ w x=q := by simp [C]
  obtain ⟨w,q,hw⟩ := sync
  refine ⟨C,⟨q,(mem q).mpr ⟨w,hw⟩⟩,mem,?_,?_,?_⟩
  · intro a x hx
    obtain ⟨u,hu⟩ := (mem x).mp hx
    refine (mem _).mpr ⟨u++[a],fun y ↦ ?_⟩
    rw [run_append,hu]
    rfl
  · intro x _ y hy
    obtain ⟨u,hu⟩ := (mem y).mp hy
    exact ⟨u,hu x⟩
  · intro D non closed z hz
    obtain ⟨x,hx⟩ := non
    obtain ⟨u,hu⟩ := (mem z).mp hz
    exact hu x ▸ stays δ D closed u hx

private theorem triangle_le (d : ℕ) : (d+1).choose 2 ≤ d^2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.choose_succ_succ' (d+1) 1,Nat.choose_one_right]
    nlinarith

/-- Collapse the closed core to one fixed point. The real prefix price is
binomial(n−c+1,2), in addition to the cost of the real core reset suffix. -/
theorem from_closed (δ : A → Q → Q) (C : Finset Q) (non : C.Nonempty)
    (closed : ∀ a x, x ∈ C → δ a x ∈ C)
    (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x=q)
    (core_word : ∃ v : List A, ∃ z, v.length ≤ (C.card-1)^2 ∧ ∀ x ∈ C, run δ v x=z) :
    ∃ w : List A, ∃ z, w.length ≤ (Fintype.card Q - C.card + 1).choose 2 + (C.card-1)^2 ∧
      w.length ≤ (Fintype.card Q - 1)^2 ∧ ∀ x, run δ w x=z := by
  classical
  let X := ↥(Cᶜ : Finset Q)
  let π (x : Q) : Option X := if h : x ∈ Cᶜ then some ⟨x,h⟩ else none
  let d (a : A) : Option X → Option X
    | none => none
    | some x => π (δ a x)
  have zero (x : Q) : π x = none ↔ x ∈ C := by
    by_cases h : x ∈ C <;> simp [π,h]
  have step (a : A) (x : Q) : d a (π x) = π (δ a x) := by
    by_cases h : x ∈ C
    · rw [(zero x).mpr h,(zero _).mpr (closed a x h)]
    · simp [π,h,d]
  have proj (u : List A) (x : Q) : run d u (π x) = π (run δ u x) := by
    induction u generalizing x with
    | nil => rfl
    | cons a u ih => change run d u (d a (π x)) = _; rw [step]; exact ih _
  obtain ⟨x₀,hx₀⟩ := non
  have onto : Function.Surjective π := by
    intro y
    cases y with
    | none => exact ⟨x₀,(zero x₀).mpr hx₀⟩
    | some x =>
      refine ⟨x.val,?_⟩
      have outside : x.val ∉ C := Finset.mem_compl.mp x.property
      simp [π,outside]
  obtain ⟨v,q,hv⟩ := sync
  have qin : q∈C := hv x₀ ▸ stays δ C closed v hx₀
  have go (y : Option X) : run d v y=none := by
    obtain ⟨x,rfl⟩ := onto y
    rw [proj,hv,(zero _).mpr qin]
  obtain ⟨u,hu,cost⟩ := Cerny63.SinkSquare.sink_triangle d none (fun _ ↦ rfl) ⟨v,none,go⟩
  have enters (x : Q) : run δ u x ∈ C :=
    (zero _).mp ((proj u x).symm.trans (hu _))
  have card : Fintype.card (Option X) = Fintype.card Q - C.card + 1 := by
    simp [X]
  rw [card] at cost
  obtain ⟨w,z,hw,donew⟩ := core_word
  have total := Nat.add_le_add cost hw
  refine ⟨u++w,z,by simpa only [List.length_append] using total,?_,fun x ↦ ?_⟩
  · have cpos := Finset.card_pos.mpr ⟨x₀,hx₀⟩
    have cle := Finset.card_le_univ C
    have nsplit : Fintype.card Q-1 = (Fintype.card Q-C.card)+(C.card-1) := by omega
    have t := triangle_le (Fintype.card Q-C.card)
    rw [List.length_append,nsplit]
    nlinarith
  · rw [run_append]
    exact donew _ (enters x)

end Cerny70.ExpansionPrice
#print axioms Cerny70.ExpansionPrice.square
#print axioms Cerny70.ExpansionPrice.endpoint_core
#print axioms Cerny70.ExpansionPrice.from_closed
