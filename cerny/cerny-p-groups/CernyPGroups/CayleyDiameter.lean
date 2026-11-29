import CernyPGroups.SinkSquare
import Mathlib

/-! Positive word diameter via a cyclic subgroup and its left cosets. -/
namespace Cerny71.CayleyDiameter

open LivePairs53 (run)
variable {A B G Q : Type} [Group G]

/-- Product in execution order for keys acting by left multiplication. -/
def value (key : A → G) : List A → G
  | [] => 1
  | a :: w => value key w * key a

theorem run_value [MulAction G Q] (key : A → G) (w : List A) (x : Q) :
    run (fun a q ↦ key a • q) w x = value key w • x := by
  induction w generalizing x with
  | nil => simp [run, value]
  | cons a w ih => simp only [run, value, ← mul_smul, ih]

private theorem value_append (key : A → G) (v w : List A) :
    value key (v ++ w) = value key w * value key v := by
  induction v with
  | nil => simp [value]
  | cons a v ih => simp [value, ih, mul_assoc]

private theorem value_replicate (key : A → G) (a : A) (i : ℕ) :
    value key (List.replicate i a) = key a ^ i := by
  induction i with
  | zero => simp [value]
  | succ i ih => simp [List.replicate_succ, value, ih, pow_succ]

/-- With a generator of order h, reach its coset in at most the index minus one
keys, after an initial power of that generator of length at most h minus one. -/
theorem cyclic_coset [Fintype G] (key : A → G)
    (generates : ∀ g : G, ∃ w : List A, value key w = g) (a : A) (g : G) :
    ∃ w : List A, w.length ≤ orderOf (key a) + (Subgroup.zpowers (key a)).index - 2 ∧
      value key w = g := by
  classical
  let H := Subgroup.zpowers (key a)
  let mk : G → G ⧸ H := QuotientGroup.mk
  let step (b : A) (x : G ⧸ H) := key b • x
  have trans (x : G ⧸ H) : ∃ w, run step w x = mk g := by
    obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective x
    obtain ⟨w, e⟩ := generates (g * r⁻¹)
    refine ⟨w, ?_⟩
    rw [← hr, show run step w (QuotientGroup.mk r) = value key w • QuotientGroup.mk r
      from run_value key w _, e, MulAction.Quotient.smul_mk]
    simp [mk, smul_eq_mul]
  obtain ⟨w, bound, x, hx, ends⟩ :=
    Cerny63.SinkSquare.first_arrival step (mk g) trans {mk 1} (by simp)
  simp only [Finset.mem_singleton] at hx
  subst x
  have eq : mk (value key w) = mk g := by
    simpa [step, run_value, mk, MulAction.Quotient.smul_mk, smul_eq_mul] using ends
  have mem : (value key w)⁻¹ * g ∈ H := QuotientGroup.eq.mp eq
  let h : H := ⟨_, mem⟩
  let i := (finEquivZPowers (isOfFinOrder_of_finite (key a))).symm h
  have pow : key a ^ (i : ℕ) = (value key w)⁻¹ * g :=
    pow_finEquivZPowers_symm_apply _ _
  have qi : Fintype.card (G ⧸ H) = H.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have pos : 0 < H.index := qi ▸ Fintype.card_pos
  have bound' : w.length ≤ H.index - 1 := by simpa only [Finset.card_singleton, qi] using bound
  refine ⟨List.replicate i.val a ++ w, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    have hi := i.isLt
    change i.val + w.length ≤ orderOf (key a) + H.index - 2
    omega
  · rw [value_append, value_replicate, pow, mul_inv_cancel_left]

/-- A nontrivial cyclic subgroup proper in a finite group gives diameter at most half the order. -/
theorem half_card [Fintype G] (key : A → G)
    (generates : ∀ g : G, ∃ w : List A, value key w = g) (a : A)
    (nontrivial : 1 < orderOf (key a)) (proper : orderOf (key a) < Fintype.card G) (g : G) :
    ∃ w : List A, w.length ≤ Fintype.card G / 2 ∧ value key w = g := by
  obtain ⟨w, size, real⟩ := cyclic_coset key generates a g
  let j := (Subgroup.zpowers (key a)).index
  let h := orderOf (key a)
  have prod : j * h = Fintype.card G := by
    simpa only [j, h, Nat.card_eq_fintype_card, Fintype.card_zpowers] using
      (Subgroup.zpowers (key a)).index_mul_card
  have h2 : 2 ≤ h := nontrivial
  have hp : h < Fintype.card G := proper
  have j2 : 2 ≤ j := by
    by_contra! low
    interval_cases j <;> simp_all
    omega
  have lower : 2 * (h + j - 2) ≤ j * h := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le j2
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le h2
    rw [hu, hv]
    rw [show 2 + v + (2 + u) - 2 = 2 + v + u by omega]
    nlinarith [Nat.zero_le (u*v)]
  exact ⟨w, by change w.length ≤ h + j - 2 at size; omega, real⟩

/-- Compile a group-generator word to actual DFA keys. -/
theorem compile [MulAction G Q] (key : A → G) (letter : A → B) (δ : B → Q → Q)
    (real : ∀ a x, δ (letter a) x = key a • x) (w : List A) (x : Q) :
    run δ (w.map letter) x = value key w • x := by
  induction w generalizing x with
  | nil => simp [run, value]
  | cons a w ih => simp [run, value, ih, real, mul_smul]

/-- In a finite group, group generation already gives positive words. -/
theorem positive_words [Finite G] (key : A → G)
    (gen : Subgroup.closure (Set.range key) = ⊤) (g : G) :
    ∃ w : List A, value key w = g := by
  let words : Submonoid G := {
    carrier := {h | ∃ w : List A, value key w = h}
    one_mem' := ⟨[], rfl⟩
    mul_mem' := by
      rintro x y ⟨v, rfl⟩ ⟨w, rfl⟩
      exact ⟨w ++ v, value_append key w v⟩ }
  have inc : Submonoid.closure (Set.range key) ≤ words := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨[a], by simp [value]⟩
  apply inc
  rw [← Subgroup.closure_toSubmonoid_of_finite, gen]
  trivial

/-- Actual DFA realizations of every group translation, with the half-order uniform budget. -/
theorem short_translations [Fintype G] [MulAction G Q] (key : A → G) (letter : A → B)
    (δ : B → Q → Q) (real : ∀ a x, δ (letter a) x = key a • x)
    (gen : Subgroup.closure (Set.range key) = ⊤) (a : A) (nontrivial : 1 < orderOf (key a))
    (proper : orderOf (key a) < Fintype.card G) (g : G) :
    ∃ w : List B, w.length ≤ Fintype.card G / 2 ∧ ∀ x : Q, run δ w x = g • x := by
  obtain ⟨w, bound, represents⟩ := half_card key (positive_words key gen) a nontrivial proper g
  refine ⟨w.map letter, by simpa using bound, fun x ↦ ?_⟩
  rw [compile key letter δ real, represents]

end Cerny71.CayleyDiameter

#print axioms Cerny71.CayleyDiameter.cyclic_coset
#print axioms Cerny71.CayleyDiameter.half_card
#print axioms Cerny71.CayleyDiameter.compile
#print axioms Cerny71.CayleyDiameter.positive_words
#print axioms Cerny71.CayleyDiameter.short_translations
