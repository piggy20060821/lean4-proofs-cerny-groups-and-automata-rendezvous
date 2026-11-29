import CernyPGroups.AmortizedCuts
import CernyPGroups.CayleyDiameter
import CernyPGroups.FastPrice
import CernyPGroups.LongPrice

namespace Cerny71.PGroupSquare
open LivePairs53 (run)
variable {A B G : Type} [Group G] [Fintype G] [DecidableEq G] {p : ℕ} [Fact p.Prime]

/-- Every synchronizing extension by arbitrary maps of a regular p-group
with sufficiently cheap physical translations has a square-length reset word. -/
theorem menu (δ : B → G → G) (hG : IsPGroup p G) (large : 2 ≤ Fintype.card G)
    (D : ℕ) (diam : 2*D ≤ Fintype.card G)
    (menu : ∀ g : G, ∃ v : List B, v.length ≤ D ∧ ∀ x, run δ v x = g*x)
    (sync : ∃ w : List B, ∃ y, ∀ x, run δ w x = y) :
    ∃ w : List B, ∃ y, w.length ≤ (Fintype.card G-1)^2 ∧ ∀ x, run δ w x=y := by
  classical
  choose v len acts using menu
  have unif (x : G) : Function.Bijective (fun j ↦ run δ (v j) x) := by
    simp only [acts]
    exact (Equiv.mulRight x).bijective
  obtain ⟨a,y,missing⟩ := FastPrice.singular δ large sync
  obtain ⟨e,he⟩ := hG.exists_card_eq
  rw [Nat.card_eq_fintype_card] at he
  have div : p ∣ Fintype.card G := by
    cases e with
    | zero => simp at he; omega
    | succ e => rw [he,pow_succ]; exact dvd_mul_left p _
  have apart (k : ℕ) (hk : p ∣ k) : ¬ p ∣ k+1 := by
    intro next
    have h1 : p ∣ 1 := (Nat.dvd_add_right hk).mp next
    exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp h1)
  apply AmortizedCuts.money δ rfl large diam (fun k ↦ p ∣ k) apart
  · intro last
    apply apart _ last
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card G)] using div
  · intro S two small
    exact ⟨fun good ↦ FastPrice.easy δ v D len acts hG a ⟨y,missing⟩ S good,
      LongPrice.grows δ v D len unif sync S (Finset.card_pos.mp (by omega)) small⟩
  · exact sync

/-- A proper-order physical generator supplies the whole menu with its real costs. -/
theorem proper_generator (key : A → G) (letter : A → B) (δ : B → G → G)
    (real : ∀ a x, δ (letter a) x = key a*x) (gen : Subgroup.closure (Set.range key) = ⊤)
    (a : A) (nontriv : 1 < orderOf (key a)) (proper : orderOf (key a) < Fintype.card G)
    (hG : IsPGroup p G) (sync : ∃ w : List B, ∃ y, ∀ x, run δ w x=y) :
    ∃ w : List B, ∃ y, w.length ≤ (Fintype.card G-1)^2 ∧ ∀ x, run δ w x=y := by
  apply menu δ hG (by omega) (Fintype.card G / 2) (by omega) _ sync
  exact CayleyDiameter.short_translations key letter δ real gen a nontriv proper

/-- Every synchronizing Cayley automaton of a noncyclic finite p-group,
with completely arbitrary additional letters, satisfies the Černý bound. -/
theorem noncyclic (key : A → G) (letter : A → B) (δ : B → G → G)
    (real : ∀ a x, δ (letter a) x = key a*x) (gen : Subgroup.closure (Set.range key) = ⊤)
    (hG : IsPGroup p G) (nc : ¬IsCyclic G)
    (sync : ∃ w : List B, ∃ y, ∀ x, run δ w x=y) :
    ∃ w : List B, ∃ y, w.length ≤ (Fintype.card G-1)^2 ∧ ∀ x, run δ w x=y := by
  classical
  obtain ⟨a,ne⟩ : ∃ a, key a ≠ 1 := by
    by_contra! one
    have le : Subgroup.closure (Set.range key) ≤ (⊥ : Subgroup G) :=
      (Subgroup.closure_le ⊥).2 (by rintro _ ⟨i,rfl⟩; exact one i)
    rw [gen] at le
    have trivial (x : G) : x=1 := (le (Subgroup.mem_top x) : x ∈ (⊥ : Subgroup G))
    exact nc ⟨1,fun x ↦ ⟨0,by simp [trivial x]⟩⟩
  have pos := orderOf_pos (key a)
  have diff := mt orderOf_eq_one_iff.mp ne
  have pr : orderOf (key a) < Fintype.card G := by
    by_contra! big
    exact nc (isCyclic_of_card_le_orderOf (key a) (by simpa using big))
  exact proper_generator key letter δ real gen a (by omega) pr hG sync

end Cerny71.PGroupSquare
#print axioms Cerny71.PGroupSquare.menu
#print axioms Cerny71.PGroupSquare.proper_generator
#print axioms Cerny71.PGroupSquare.noncyclic
