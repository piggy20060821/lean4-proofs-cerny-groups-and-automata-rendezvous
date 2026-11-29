import CernyPGroups.SingleCluster

/-! A full-order physical left multiplication has one actual functional cycle. -/
namespace Cerny71.FullOrder

open Cerny63.FixedCycles (Cycles cycleAt cycleAt_step label)
open LivePairs53 (run)

variable {G A : Type} [Group G] [Fintype G]

theorem one_cycle (g : G) (full : orderOf g = Fintype.card G)
    (f : G → G) (real : ∀ x, f x = g*x) : Nat.card (Cycles f) = 1 := by
  classical
  have top : Subgroup.zpowers g = ⊤ := by
    apply (Subgroup.zpowers g).eq_top_of_card_eq
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card]
    exact full
  have power (x : G) : ∃ i : ℕ, g^i = x := by
    have mem : x ∈ Subgroup.zpowers g := top.ge (Subgroup.mem_top x)
    let h : Subgroup.zpowers g := ⟨x, mem⟩
    exact ⟨((finEquivZPowers (isOfFinOrder_of_finite g)).symm h).val,
      pow_finEquivZPowers_symm_apply _ h⟩
  have same (i : ℕ) : cycleAt f (g^i) = cycleAt f 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', ← real, cycleAt_step, ih]
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, ⟨label f 1⟩⟩
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  obtain ⟨i,rfl⟩ := power x
  obtain ⟨j,rfl⟩ := power y
  exact Subtype.ext ((same i).trans (same j).symm)

theorem square [DecidableEq G] [Fintype A] [DecidableEq A]
    (δ : A → G → G) (a : A) (g : G) (real : ∀ x, δ a x = g*x)
    (full : orderOf g = Fintype.card G) (large : 2 ≤ Fintype.card G)
    (sync : ∃ w : List A, ∃ y, ∀ x, run δ w x = y) :
    ∃ w : List A, ∃ y, w.length ≤ (Fintype.card G-1)^2 ∧ ∀ x, run δ w x = y := by
  obtain ⟨w, ⟨y, reset⟩, cost⟩ :=
    Cerny64.SingleCluster.single_cluster_square δ a large (one_cycle g full (δ a) real) sync
  exact ⟨w, y, cost, reset⟩

end Cerny71.FullOrder

#print axioms Cerny71.FullOrder.one_cycle
#print axioms Cerny71.FullOrder.square
