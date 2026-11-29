import Mathlib
import CernyPGroups.LivePairs
import CernyPGroups.FixedCycles

/-! The rank of the difference controls the total fixed-space dimension of two letters. -/
namespace Cerny63.CycleRank
open LinearMap Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem rank_difference (A B : V →ₗ[K] V) :
    finrank K (ker A) + finrank K (ker B) + finrank K (range A ⊔ range B : Submodule K V) ≤
      finrank K (range (A-B)) + finrank K (ker A ⊓ ker B : Submodule K V) + finrank K V := by
  let D := ker (A-B)
  let L := A.domRestrict D
  have equalOn (x : D) : A x.val = B x.val := sub_eq_zero.mp x.property
  have rangeSub : range L ≤ range A ⊓ range B := by
    rintro y ⟨x,rfl⟩
    exact ⟨⟨x.val,rfl⟩, ⟨x.val,(equalOn x).symm⟩⟩
  let incl : ker L →ₗ[K] (ker A ⊓ ker B : Submodule K V) :=
    { toFun := fun x ↦ ⟨x.val.val, x.property, (equalOn x.val).symm.trans x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective incl := by
    intro x y eq
    exact Subtype.ext (Subtype.ext (show x.val.val = y.val.val from congrArg (fun z : ↥(ker A ⊓ ker B : Submodule K V) ↦ z.val) eq))
  have hr := Submodule.finrank_mono rangeSub
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (range A) (range B)
  have hl := L.finrank_range_add_finrank_ker
  have hd := (A-B).finrank_range_add_finrank_ker
  have ha := A.finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  change finrank K (range L) + finrank K (ker L) = finrank K (ker (A-B)) at hl
  omega

variable {Q : Type}

def pull (K : Type*) [Field K] (f : Q → Q) : (Q → K) →ₗ[K] (Q → K) where
  toFun x := x ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def defect (K : Type*) [Field K] (f : Q → Q) := LinearMap.id - pull K f

private theorem range_steps (δ : Bool → Q → Q) (a : Bool) (t : Q → K) :
    t - t ∘ δ a ∈ range (defect K (δ false)) ⊔ range (defect K (δ true)) := by
  cases a
  · exact Submodule.mem_sup_left ⟨t,rfl⟩
  · exact Submodule.mem_sup_right ⟨t,rfl⟩

private theorem range_words (δ : Bool → Q → Q) (w : List Bool) (t : Q → K) :
    t - t ∘ LivePairs53.run δ w ∈ range (defect K (δ false)) ⊔ range (defect K (δ true)) := by
  induction w with
  | nil =>
    change t-t ∈ _
    simp
  | cons a w ih =>
    have step := range_steps δ a (t ∘ LivePairs53.run δ w)
    convert (range (defect K (δ false)) ⊔ range (defect K (δ true))).add_mem ih step using 1
    ext q
    simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,LivePairs53.run]
    abel

omit [Field K] in
private theorem common_value (δ : Bool → Q → Q) (w : List Bool) (t : Q → K)
    (fixed : ∀ a, t = t ∘ δ a) (x : Q) : t x = t (LivePairs53.run δ w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact (congrFun (fixed a) x).trans (ih (δ a x))

theorem reset_defects (δ : Bool → Q → Q) (w : List Bool) (z : Q)
    (reset : ∀ x, LivePairs53.run δ w x=z) (move : ∃ a, δ a z ≠ z) :
    finrank K (ker (defect K (δ false)) ⊓ ker (defect K (δ true)) : Submodule K (Q → K)) ≤ 1 ∧
    range (defect K (δ false)) ⊔ range (defect K (δ true)) = ⊤ := by
  classical
  let H := ker (defect K (δ false)) ⊓ ker (defect K (δ true))
  let ev : H →ₗ[K] K := (LinearMap.proj z).comp H.subtype
  have evaluate (s : H) (x : Q) : s.val x = s.val z := by
    have same (a : Bool) : s.val = s.val ∘ δ a := by
      cases a
      · exact sub_eq_zero.mp s.property.1
      · exact sub_eq_zero.mp s.property.2
    simpa [reset] using common_value δ w s.val same x
  have inj : Function.Injective ev := by
    intro s t eq
    apply Subtype.ext
    funext x
    exact (evaluate s x).trans (eq.trans (evaluate t x).symm)
  refine ⟨by simpa using LinearMap.finrank_le_finrank_of_injective inj,?_⟩
  let R : Submodule K (Q → K) := range (defect K (δ false)) ⊔ range (defect K (δ true))
  obtain ⟨a,ha⟩ := move
  let e : Q → K := fun q ↦ if q=z then 1 else 0
  have endShift : ∀ t : Q → K, t - Function.const Q (t z) ∈ R := by
    intro t
    simpa [R,Function.comp_def,reset,Function.const_def] using range_words δ w t
  have hleft : e - e ∘ δ a ∈ R := range_steps δ a e
  have hright : e ∘ δ a ∈ R := by simpa [e,ha,Function.comp_def] using endShift (e ∘ δ a)
  have eIn : e ∈ R := by simpa using R.add_mem hleft hright
  have oneIn : Function.const Q (1 : K) ∈ R := by
    simpa [e] using R.sub_mem eIn (endShift e)
  apply top_unique
  intro t _
  have c : Function.const Q (t z) ∈ R := by
    have eq : t z • Function.const Q (1 : K) = Function.const Q (t z) := by
      funext x
      simp [Pi.smul_apply]
    rw [←eq]
    exact R.smul_mem (t z) oneIn
  simpa using R.add_mem (endShift t) c

variable [Fintype Q]

/-- Any resetting word whose target is moved by at least one letter suffices. -/
theorem fixed_sum_le (δ : Bool → Q → Q) (w : List Bool) (z : Q)
    (reset : ∀ x, LivePairs53.run δ w x=z) (move : ∃ a, δ a z ≠ z) :
    finrank K (ker (defect K (δ false))) + finrank K (ker (defect K (δ true))) ≤
        finrank K (range (pull K (δ false) - pull K (δ true))) + 1 := by
  obtain ⟨hk,ht⟩ := reset_defects (K:=K) δ w z reset move
  have bound := rank_difference (defect K (δ true)) (defect K (δ false))
  rw [sup_comm,ht,finrank_top,inf_comm] at bound
  have eq : defect K (δ true) - defect K (δ false) = pull K (δ false) - pull K (δ true) := by
    unfold defect
    abel
  rw [eq] at bound
  omega

def table (K : Type*) [Field K] [DecidableEq Q] (f : Q → Q) : Matrix Q Q K :=
  fun x y ↦ if f x=y then 1 else 0

theorem pull_eq_table [DecidableEq Q] (f : Q → Q) : (table K f).mulVecLin = pull K f := by
  apply LinearMap.ext
  intro t
  funext x
  simp [Matrix.mulVec,dotProduct,table,pull,Function.comp_def]

omit [Fintype Q] in
theorem kernel_fixed (f : Q → Q) : ker (defect K f) = FixedCycles.fixed (K:=K) f := by
  ext t
  change t-t ∘ f=0 ↔ ∀ x, t (f x)=t x
  rw [sub_eq_zero]
  exact ⟨fun eq x ↦ (congrFun eq x).symm, fun h ↦ funext (fun x ↦ (h x).symm)⟩

/-- Counts genuine periodic orbits of the two physical keys, with no connectedness assumption. -/
theorem cycles_le_rank [DecidableEq Q] (δ : Bool → Q → Q) (w : List Bool) (z : Q)
    (reset : ∀ x, LivePairs53.run δ w x=z) (move : ∃ a, δ a z≠z) :
    Nat.card (FixedCycles.Cycles (δ false)) + Nat.card (FixedCycles.Cycles (δ true))
      ≤ (table K (δ false) - table K (δ true)).rank + 1 := by
  have bound := fixed_sum_le (K:=K) δ w z reset move
  rw [← FixedCycles.finrank_fixed (K:=K) (δ false),
      ← FixedCycles.finrank_fixed (K:=K) (δ true),← kernel_fixed,← kernel_fixed]
  have linear (S T : Matrix Q Q K) : (S-T).mulVecLin = S.mulVecLin - T.mulVecLin := by
    apply LinearMap.ext
    intro v
    exact Matrix.sub_mulVec S T v
  rw [Matrix.rank,linear,pull_eq_table,pull_eq_table]
  exact bound

theorem rank_two_one_cycle [DecidableEq Q] (δ : Bool → Q → Q) (w : List Bool) (z : Q)
    (reset : ∀ x, LivePairs53.run δ w x=z) (move : ∃ a, δ a z≠z)
    (rank2 : (table K (δ false) - table K (δ true)).rank ≤ 2) :
    ∃ a, Nat.card (FixedCycles.Cycles (δ a)) = 1 := by
  have hb := cycles_le_rank (K:=K) δ w z reset move
  have pos (a : Bool) : 0 < Nat.card (FixedCycles.Cycles (δ a)) :=
    Nat.card_pos_iff.mpr ⟨⟨FixedCycles.label (δ a) z⟩, inferInstance⟩
  have h₁ := pos false
  have h₂ := pos true
  by_cases h : Nat.card (FixedCycles.Cycles (δ false)) = 1
  · exact ⟨false,h⟩
  · exact ⟨true,by omega⟩

end Cerny63.CycleRank
#print axioms Cerny63.CycleRank.rank_difference
#print axioms Cerny63.CycleRank.reset_defects
#print axioms Cerny63.CycleRank.fixed_sum_le

#print axioms Cerny63.CycleRank.cycles_le_rank
#print axioms Cerny63.CycleRank.rank_two_one_cycle
