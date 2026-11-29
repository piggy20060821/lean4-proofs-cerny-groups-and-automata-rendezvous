import CernyPGroups.FixedCycles

/-! Enumerate a unique physical cycle and bound the uniform entrance depth
by the number of states outside that cycle. -/
namespace Cerny64.EnumerateCycle
open Function Cerny63.FixedCycles
variable {Q : Type} [Fintype Q]

/-- Before the first hit a single deterministic orbit is injective and remains
outside S. Thus every attainable closed target is entered by time n-|S|. -/
private theorem depth [DecidableEq Q] (f : Q → Q) (S : Finset Q)
    (closed : ∀ q∈S,f q∈S) (x : Q) (hit : ∃ k : ℕ,f^[k] x∈S) :
    f^[Fintype.card Q-S.card] x∈S := by
  classical
  let d := Nat.find hit
  have endAt : f^[d] x∈S := Nat.find_spec hit
  have first (k : ℕ) (hk : k<d) : f^[k] x∉S := Nat.find_min hit hk
  have distinct (i j : Fin d) (lt : i<j) : f^[i.val] x≠f^[j.val] x := by
    intro eq
    have dest : f^[(d-j.val)+i.val] x∈S := by
      rw [iterate_add_apply,eq,←iterate_add_apply,Nat.sub_add_cancel j.isLt.le]
      exact endAt
    exact first _ (by have il := i.isLt; have jl := j.isLt; change i.val<j.val at lt; omega) dest
  let traj (i : Fin d) : ↥Sᶜ := ⟨f^[i.val] x,Finset.mem_compl.mpr (first _ i.isLt)⟩
  have inj : Injective traj := by
    intro i j e
    have same : f^[i.val] x=f^[j.val] x := congrArg Subtype.val e
    rcases lt_trichotomy i j with lo|eq|hi
    · exact False.elim (distinct i j lo same)
    · exact eq
    · exact False.elim (distinct j i hi same.symm)
  have le : d ≤ Fintype.card Q-S.card := by
    simpa [Finset.card_compl] using Fintype.card_le_of_injective traj inj
  have stay (k : ℕ) : f^[k] (f^[d] x)∈S := by
    induction k with
    | zero => exact endAt
    | succ k ih => rw [iterate_succ_apply']; exact closed _ ih
  have late := stay ((Fintype.card Q-S.card)-d)
  rwa [←iterate_add_apply,Nat.sub_add_cancel le] at late

private theorem rotate_val {m : ℕ} (i : Fin m) : (finRotate m i).val=(i.val+1)%m := by
  let : NeZero m := i.neZero
  rw [finRotate_apply]
  change (i.val+(1%m))%m=(i.val+1)%m
  rw [Nat.add_mod_mod]

/-- The physical cycle cardinality and addresses are produced, not required. -/
theorem enumerate (f : Q → Q) (one : Nat.card (Cycles f)=1) :
    ∃ m : ℕ,0 < m ∧ ∃ c : Fin m ↪ Q,
      (∀ i,f (c i)=c (finRotate m i)) ∧
      ∀ x,∃ i,f^[Fintype.card Q-m] x=c i := by
  classical
  obtain ⟨C,uniq⟩ := Nat.card_eq_one_iff_exists.mp one
  obtain ⟨y,periodic,orb⟩ := actual_cycle f C
  let m := minimalPeriod f y
  obtain ⟨k,kpos,hk⟩ := periodic
  have pos : 0 < m := hk.minimalPeriod_pos kpos
  let c : Fin m ↪ Q := ⟨fun i ↦ f^[i.val] y,fun i j eq ↦
    Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp eq)⟩
  have rot (i : Fin m) : f (c i)=c (finRotate m i) := by
    change f (f^[i.val] y)=f^[(finRotate m i).val] y
    rw [←iterate_succ_apply' f i.val y,rotate_val]
    exact ((isPeriodicPt_minimalPeriod f y).iterate_mod_apply _).symm
  let S := Finset.univ.map c
  have mem (q : Q) : q∈S ↔ ∃ i,c i=q := by simp [S]
  have length : S.card=m := by simp [S]
  have yIn : y∈C.val := orb ▸ ⟨0,rfl⟩
  have closed (q : Q) (hq : q∈S) : f q∈S := by
    obtain ⟨i,rfl⟩ := (mem q).mp hq
    exact (mem _).mpr ⟨_,(rot i).symm⟩
  refine ⟨m,pos,c,rot,?_⟩
  intro x
  have inLabel : y∈(label f x).val := uniq (label f x) ▸ yIn
  obtain ⟨j,eq⟩ := inLabel.2
  have reached : ∃j : ℕ,f^[j] x∈S := ⟨j,eq ▸ (mem _).mpr ⟨⟨0,pos⟩,rfl⟩⟩
  obtain ⟨i,ei⟩ := (mem _).mp (depth f S closed x reached)
  exact ⟨i,by simpa only [length] using ei.symm⟩

#print axioms enumerate
end Cerny64.EnumerateCycle
