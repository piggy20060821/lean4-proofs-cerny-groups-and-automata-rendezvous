import CernyPGroups.CycleExtension
import CernyPGroups.EnumerateCycle
import CernyPGroups.PhysicalBudget
import CernyPGroups.BinarySquareBridge

/-! End-to-end square bounds for a physical one-cluster letter and for
two physical letters of matrix difference rank at most two. -/
namespace Cerny64.SingleCluster
open LivePairs53 (run)
open Cerny63.FixedCycles (Cycles)
open Cerny63.FixedReturn (pre)
open Cerny64.SupportDynamics (core core_mem card_core repeat_run)
variable {A Q : Type} [Fintype Q] [DecidableEq Q]

private theorem from_enumeration (δ : A → Q → Q) (a : A) (large : 2 ≤ Fintype.card Q)
    (sync : ∃ w : List A, ∃ q, ∀x,run δ w x=q) {m : ℕ} (positive : 0 < m)
    (c : Fin m ↪ Q) (lands : ∀x, ∃i,(δ a)^[Fintype.card Q-m] x=c i)
    (extension : 1 < m → ∀ S⊆core c,0<S.card → S.card<(core c).card →
      ∃ u : List A,u.length ≤ Fintype.card Q ∧
        S.card<(pre δ (core c) (u++List.replicate (Fintype.card Q-m) a) S).card) :
    ∃ w : List A,(∃z,∀x,run δ w x=z) ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  classical
  let v := List.replicate (Fintype.card Q-m) a
  have enter (x : Q) : run δ v x∈core c := by
    obtain ⟨i,h⟩ := lands x
    apply (core_mem c).mpr
    exact ⟨i,by simpa only [v,repeat_run] using h.symm⟩
  by_cases more : 1 < m
  · obtain ⟨w,q,reset⟩ := sync
    exact Cerny64.PhysicalBudget.physical_square δ (core c) v
      (by simpa only [card_core] using more) (by simp [v]) enter
      ⟨w,q,fun x _ ↦ reset x⟩ (extension more)
  · have one : m=1 := by omega
    subst m
    refine ⟨v,⟨c 0,?_⟩,?_⟩
    · intro x
      obtain ⟨i,hi⟩ := (core_mem c).mp (enter x)
      rw [Subsingleton.elim i 0] at hi
      exact hi.symm
    · simp only [v,List.length_replicate]
      have ge : 1 ≤ Fintype.card Q-1 := by omega
      nlinarith

/-- A synchronizable finite deterministic automaton with a one-cluster
physical letter has a genuine square-budget reset word. -/
theorem single_cluster_square [Fintype A] [DecidableEq A] (δ : A → Q → Q) (a : A)
    (large : 2 ≤ Fintype.card Q) (single : Nat.card (Cycles (δ a))=1)
    (sync : ∃ w : List A, ∃ q, ∀x,run δ w x=q) :
    ∃ w : List A,(∃z,∀x,run δ w x=z) ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  obtain ⟨m,hm,c,step,lands⟩ := Cerny64.EnumerateCycle.enumerate (δ a) single
  apply from_enumeration δ a large sync hm c lands
  intro _ S hs pos small
  exact Cerny64.CycleExtension.relative δ a hm c step lands sync S hs pos small

/-- No connectedness, sink, alphabet classification, or one-cluster theorem
is an input. The binary letter difference may be ranked over any field. -/
theorem binary_rank_two_square {K : Type*} [Field K] (δ : Bool → Q → Q)
    (large : 2 ≤ Fintype.card Q) (sync : ∃ w : List Bool, ∃ q, ∀x,run δ w x=q)
    (rank2 : (Cerny63.CycleRank.table K (δ false)-Cerny63.CycleRank.table K (δ true)).rank ≤ 2) :
    ∃ w : List Bool,(∃z,∀x,run δ w x=z) ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  apply Cerny63.BinarySquareBridge.binary_square_of_one_cluster δ large sync rank2
  rintro ⟨a,one⟩
  exact single_cluster_square δ a large one sync

#print axioms single_cluster_square
#print axioms binary_rank_two_square
end Cerny64.SingleCluster
