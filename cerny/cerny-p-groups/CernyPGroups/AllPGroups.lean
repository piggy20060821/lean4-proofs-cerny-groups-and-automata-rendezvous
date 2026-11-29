import CernyPGroups.PGroupSquare
import CernyPGroups.FullOrder

/-! Every finite p-group is a Černý group. The witness is a word over the
original alphabet, which may contain arbitrary additional maps. -/
namespace Cerny71.AllPGroups
open LivePairs53 (run)
variable {A B G Q : Type} [Group G] [Fintype G] [Fintype B] {p : ℕ} [Fact p.Prime]

theorem square (key : A → G) (letter : A → B) (δ : B → G → G)
    (real : ∀ a x, δ (letter a) x = key a*x) (gen : Subgroup.closure (Set.range key) = ⊤)
    (hG : IsPGroup p G) (large : 2 ≤ Fintype.card G)
    (sync : ∃ w : List B, ∃ y, ∀ x, run δ w x=y) :
    ∃ w : List B, ∃ y, w.length ≤ (Fintype.card G-1)^2 ∧ ∀ x, run δ w x=y := by
  classical
  obtain ⟨a,ne⟩ : ∃ a, key a ≠ 1 := by
    by_contra! one
    have le : Subgroup.closure (Set.range key) ≤ (⊥ : Subgroup G) :=
      (Subgroup.closure_le ⊥).2 (by rintro _ ⟨i,rfl⟩; exact one i)
    rw [gen] at le
    have trivial (x : G) : x=1 := (le (Subgroup.mem_top x) : x ∈ (⊥ : Subgroup G))
    obtain ⟨s,t,diff⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card G by omega)
    exact diff ((trivial s).trans (trivial t).symm)
  by_cases full : orderOf (key a) = Fintype.card G
  · exact FullOrder.square δ (letter a) (key a) (real a) full large sync
  · have le : orderOf (key a) ≤ Fintype.card G := by simpa using orderOf_le_card (x:=key a)
    have pos := orderOf_pos (key a)
    have diff := mt orderOf_eq_one_iff.mp ne
    exact PGroupSquare.proper_generator key letter δ real gen a (by omega) (by omega) hG sync

/-- A physical labeling of the states is enough; only the displayed keys
have prescribed actions. -/
theorem labelled [Fintype Q] (e : Q ≃ G) (key : A → G) (letter : A → B) (δ : B → Q → Q)
    (real : ∀ a x, e (δ (letter a) x) = key a*e x)
    (gen : Subgroup.closure (Set.range key) = ⊤) (hG : IsPGroup p G)
    (large : 2 ≤ Fintype.card Q) (sync : ∃ w : List B, ∃ y, ∀ x, run δ w x=y) :
    ∃ w : List B, ∃ y, w.length ≤ (Fintype.card Q-1)^2 ∧ ∀ x, run δ w x=y := by
  let σ (b : B) (g : G) := e (δ b (e.symm g))
  have acts (w : List B) (x : Q) : run σ w (e x) = e (run δ w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change run σ w (e (δ a (e.symm (e x)))) = e (run δ w (δ a x))
      simpa using ih (δ a x)
  have eq := Fintype.card_congr e
  obtain ⟨w,t,hit⟩ := sync
  have sync' : ∀ g, run σ w g = e t := by
    intro g
    simpa using (acts w (e.symm g)).trans (congrArg e (hit _))
  obtain ⟨z,q,cost,reset⟩ := square key letter σ
    (fun a g ↦ by simpa [σ] using real a (e.symm g)) gen hG (by omega) ⟨w,e t,sync'⟩
  refine ⟨z,e.symm q,by simpa [eq] using cost,fun x ↦ e.injective ?_⟩
  simpa using (acts z x).symm.trans (reset (e x))

end Cerny71.AllPGroups
#print axioms Cerny71.AllPGroups.square
#print axioms Cerny71.AllPGroups.labelled
