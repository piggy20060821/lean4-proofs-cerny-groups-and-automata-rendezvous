import CernyPGroups.FixedReturn

/-! Actual repetitions, mass preservation and the observable period of a labelled cycle. -/
namespace Cerny64.SupportDynamics
open LivePairs53 (run)
open Cerny57.RelativeCut (run_append)
open Fin.NatCast
open Function
open scoped BigOperators
variable {Q A : Type} {m : ℕ}

def core (c : Fin m ↪ Q) := Finset.univ.map c

@[simp] theorem card_core (c : Fin m ↪ Q) : (core c).card = m := by simp [core]

theorem core_mem (c : Fin m ↪ Q) {x : Q} : x ∈ core c ↔ ∃ i, c i=x := by simp [core]

theorem repeat_run (δ : A → Q → Q) (a : A) (k : ℕ) (x : Q) :
    run δ (List.replicate k a) x = (δ a)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,run,ih,iterate_succ_apply]

theorem travel [NeZero m] (f : Q → Q) (c : Fin m ↪ Q) (step : ∀ i,f (c i)=c (finRotate m i))
    (k : ℕ) (i : Fin m) : f^[k] (c i) = c (i + (k : Fin m)) := by
  induction k with
  | zero => simp
  | succ k ih => simp [iterate_succ_apply',ih,step,finRotate_apply,add_assoc]

theorem rotate_sum [NeZero m] (f : Q → Q) (c : Fin m ↪ Q)
    (step : ∀ i,f (c i)=c (finRotate m i)) (k : ℕ) (v : Q → ℚ) :
    ∑ x ∈ core c,v (f^[k] x) = ∑ x ∈ core c,v x := by
  simp only [core,Finset.sum_map,travel f c step]
  exact Equiv.sum_comp (Equiv.addRight (k : Fin m)) (fun i ↦ v (c i))

theorem level_period [NeZero m] (f : Q → Q) (c : Fin m ↪ Q)
    (step : ∀ i,f (c i)=c (finRotate m i)) (e : ℕ) (lands : ∀ x, ∃ i,f^[e] x=c i)
    (x : Q) : f^[e] (f^[m] x) = f^[e] x := by
  rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply]
  obtain ⟨i,hi⟩ := lands x
  rw [hi,travel f c step]
  simp

theorem hit [NeZero m] (δ : A → Q → Q) (a : A) (c : Fin m ↪ Q)
    (step : ∀ i,δ a (c i)=c (finRotate m i)) (e : ℕ) (lands : ∀ x, ∃ i,(δ a)^[e] x=c i)
    (i : Fin m) (sync : ∃ w : List A,∃ q,∀x,run δ w x=q) :
    ∃ w : List A, ∀ x,(δ a)^[e] (run δ w x)=c i := by
  obtain ⟨w,q,hw⟩ := sync
  obtain ⟨j,hj⟩ := lands q
  let k : Fin m := i-j
  refine ⟨w ++ List.replicate k.val a, fun x ↦ ?_⟩
  rw [run_append,hw,repeat_run,← iterate_add_apply,Nat.add_comm,iterate_add_apply,hj,travel _ c step]
  congr 1
  simp [k]

end Cerny64.SupportDynamics
#print axioms Cerny64.SupportDynamics.hit
