import CernyPGroups.ModularOrbit
import CernyPGroups.ExpansionPrice

namespace Cerny71.FastPrice
open LivePairs53 (run)
open Cerny57.RelativeCut (pull)
open Finset
variable {A G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {p : ℕ} [Fact p.Prime]

/-- It suffices to price a singular letter followed by a physical translation.
The letter can change arbitrary rows in arbitrary directions. -/
theorem easy (δ : A → G → G) (v : G → List A) (D : ℕ)
    (lengths : ∀ g, (v g).length ≤ D) (acts : ∀ g x, run δ (v g) x=g*x)
    (hG : IsPGroup p G) (a : A) (missing : ∃ y, ∀ x, δ a x ≠ y)
    (S : Finset G) (good : ¬p ∣ S.card) :
    ∃ w : List A, w.length ≤ D+1 ∧ S.card < (pull δ w S).card := by
  classical
  let c (y : G) := (univ.filter fun x ↦ δ a x=y).card
  let b (g : G) := ∑ y ∈ S, c (g*y)
  have total : ∑ y, c y = Fintype.card G := by
    simpa [c] using sum_card_fiberwise_eq_card_filter (univ : Finset G) univ (δ a)
  have av : ∑ g, b g = ∑ _g : G, S.card := by
    dsimp [b]
    rw [Finset.sum_comm]
    have row (y : G) : ∑ g, c (g*y) = Fintype.card G :=
      (Equiv.sum_comp (Equiv.mulRight y) c).trans total
    simp [row, Nat.mul_comm]
  let z (y : G) : ZMod p := (c y : ZMod p)-1
  have nz : z ≠ 0 := by
    obtain ⟨y,hy⟩ := missing
    have cy : c y=0 := by simp [c,hy]
    intro e
    have h := congrFun e y
    simp [z,cy] at h
  obtain ⟨t,ht⟩ := Cerny71.ModularOrbit.detects hG
    (fun x y : G ↦ ⟨y*x⁻¹, by change y*x⁻¹*x=y; group⟩) S good z nz
  have diff : b t ≠ S.card := by
    intro eq
    apply ht
    change (∑ y ∈ S, ((c (t*y) : ZMod p)-1))=0
    simp only [sum_sub_distrib,←Nat.cast_sum,sum_const,nsmul_eq_mul,mul_one]
    change (b t : ZMod p) - S.card = 0
    rw [eq,sub_self]
  obtain ⟨g,up⟩ : ∃ g, S.card < b g := by
    by_contra! small
    have lt := Finset.sum_lt_sum (s:=univ) (fun g _ ↦ small g)
      ⟨t,mem_univ t,lt_of_le_of_ne (small t) diff⟩
    exact lt.ne av
  refine ⟨a :: v g⁻¹, by simpa using Nat.add_le_add_right (lengths g⁻¹) 1,?_⟩
  have count' (y : G) : c (g*y) = (univ.filter fun x ↦ g⁻¹ * δ a x=y).card := by
    dsimp [c]
    apply congrArg Finset.card
    ext x
    simp [inv_mul_eq_iff_eq_mul]
  have eq : b g = (pull δ (a :: v g⁻¹) S).card := by
    dsimp [b]
    simp only [count',sum_card_fiberwise_eq_card_filter]
    congr 1
    ext x
    simp [run,acts]
  exact eq ▸ up

theorem singular {Q : Type} [Fintype Q] [DecidableEq Q] (δ : A → Q → Q)
    (large : 2 ≤ Fintype.card Q) (sync : ∃ w : List A, ∃ y, ∀ x, run δ w x=y) :
    ∃ a y, ∀ x, δ a x ≠ y := by
  classical
  by_contra! all
  have sur (w : List A) : Function.Surjective (run δ w) := by
    induction w with
    | nil => exact Function.surjective_id
    | cons a w ih => exact ih.comp (all a)
  obtain ⟨w,y,hw⟩ := sync
  have one (x : Q) : x=y := by obtain ⟨z,hz⟩ := sur w x; exact hz ▸ hw z
  have eq : (univ : Finset Q) = {y} := by ext x; simp [one]
  have := congrArg Finset.card eq
  simp at this
  omega

end Cerny71.FastPrice
#print axioms Cerny71.FastPrice.easy
#print axioms Cerny71.FastPrice.singular
