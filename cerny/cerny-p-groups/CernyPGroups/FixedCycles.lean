import Mathlib

/- Fixed functions on a finite deterministic map are arbitrary values on
its actual periodic orbits (each orbit counted once, including a loop). -/
namespace Cerny63.FixedCycles
open Function
variable {Q K : Type*} [Field K]

def cycleAt (f : Q → Q) (x : Q) : Set Q :=
  {y | y ∈ periodicPts f ∧ ∃ i : ℕ, f^[i] x = y}

abbrev Cycles (f : Q → Q) := Set.range (cycleAt f)

def label (f : Q → Q) (x : Q) : Cycles f := ⟨cycleAt f x, x, rfl⟩

theorem cycleAt_step (f : Q → Q) (x : Q) : cycleAt f (f x) = cycleAt f x := by
  ext y
  constructor
  · rintro ⟨hy,i,hi⟩
    exact ⟨hy,i+1,by rwa [iterate_succ_apply]⟩
  · rintro ⟨hy,_|i,hi⟩
    · change x = y at hi
      subst y
      obtain ⟨k,hk,ret⟩ := hy
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      exact ⟨⟨k+1,by omega,ret⟩,k,by simpa [iterate_succ_apply] using ret.eq⟩
    · exact ⟨hy,i,by rwa [iterate_succ_apply] at hi⟩

private theorem periodic_reached [Finite Q] (f : Q → Q) (x : Q) :
    ∃ k : ℕ, f^[k] x ∈ periodicPts f := by
  classical
  obtain ⟨i,j,eq,ne⟩ : ∃ i j : ℕ, f^[i] x=f^[j] x ∧ i≠j := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] x)
  wlog lt : i<j generalizing i j
  · exact this j i eq.symm ne.symm (by omega)
  exact ⟨i,j-i,by omega,by
    change f^[j-i] (f^[i] x)=f^[i] x
    rw [←iterate_add_apply,Nat.sub_add_cancel lt.le,eq]⟩

omit [Field K] in
private theorem const_iter {f : Q → Q} {g : Q → K} (h : ∀ x,g (f x)=g x)
    (i : ℕ) (x : Q) : g (f^[i] x)=g x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',h,ih]

/-- Every label is exactly the forward orbit of a periodic point. -/
theorem actual_cycle [Finite Q] (f : Q → Q) (C : Cycles f) :
    ∃ y ∈ periodicPts f, C.val=Set.range (fun i : ℕ ↦ f^[i] y) := by
  obtain ⟨_,x,rfl⟩ := C
  obtain ⟨k,hy⟩ := periodic_reached f x
  let y := f^[k] x
  have same (i : ℕ) : cycleAt f (f^[i] x)=cycleAt f x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',cycleAt_step,ih]
  refine ⟨y,hy,?_⟩
  change cycleAt f x=_
  rw [←same k]
  ext z
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨i,rfl⟩
    obtain ⟨g,pos,per⟩ := hy
    exact ⟨⟨g,pos,per.apply_iterate i⟩,i,rfl⟩

omit [Field K] in
theorem label_eq_constant [Finite Q] {f : Q → Q} {g : Q → K}
    (h : ∀ x,g (f x)=g x) {x y : Q} (eq : label f x=label f y) : g x=g y := by
  obtain ⟨i,hi⟩ := periodic_reached f x
  have mem : f^[i] x ∈ (label f x).val := ⟨hi,i,rfl⟩
  rw [eq] at mem
  obtain ⟨j,hj⟩ := mem.2
  exact (const_iter h i x).symm.trans ((congrArg g hj).symm.trans (const_iter h j y))

def fixed (f : Q → Q) : Submodule K (Q → K) where
  carrier := {g | ∀ x,g (f x)=g x}
  zero_mem' := fun _ ↦ rfl
  add_mem' := fun hg hh x ↦ congrArg₂ (· + ·) (hg x) (hh x)
  smul_mem' := fun c _ hg x ↦ congrArg (c • ·) (hg x)

noncomputable def cycleEquiv [Finite Q] (f : Q → Q) :
    fixed (K:=K) f ≃ₗ[K] (Cycles f → K) where
  toFun g C := g.val C.property.choose
  invFun h := ⟨fun x ↦ h (label f x), fun x ↦ congrArg h (Subtype.ext (cycleAt_step f x))⟩
  left_inv g := by
    ext x
    exact label_eq_constant g.property (Subtype.ext (label f x).property.choose_spec)
  right_inv h := by
    funext C
    exact congrArg h (Subtype.ext C.property.choose_spec)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_fixed [Finite Q] (f : Q → Q) :
    Module.finrank K (fixed (K:=K) f)=Nat.card (Cycles f) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype (Cycles f) := Fintype.ofFinite _
  rw [(cycleEquiv (K:=K) f).finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]

#print axioms actual_cycle
#print axioms cycleEquiv
#print axioms finrank_fixed
end Cerny63.FixedCycles
