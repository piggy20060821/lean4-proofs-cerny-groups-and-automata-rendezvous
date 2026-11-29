import CernyPGroups.CycleRank
import CernyPGroups.SinkSquare

/-! A conditional reduction for two physical letters of transition difference
rank at most two. The use of a one-cluster result is an explicit theorem
argument on this very automaton. The common fixed point branch is unconditional. -/
namespace Cerny63.BinarySquareBridge
open LivePairs53 (run)
open Cerny63.CycleRank (rank_two_one_cycle table)
variable {Q : Type} [Fintype Q] [DecidableEq Q] {K : Type*} [Field K]

/-- Under an explicitly supplied one-cluster bound, the physical binary
rank-two case admits a square-budget reset. The tested rank is over any field. -/
theorem binary_square_of_one_cluster (δ : Bool → Q → Q) (large : 2 ≤ Fintype.card Q)
    (sync : ∃ w : List Bool, ∃ z, ∀ x,run δ w x=z)
    (rank2 : (table K (δ false)-table K (δ true)).rank ≤ 2)
    (oneCluster : (∃ a, Nat.card (FixedCycles.Cycles (δ a))=1) →
      ∃ w : List Bool,(∃ z, ∀ x,run δ w x=z) ∧ w.length ≤ (Fintype.card Q-1)^2) :
    ∃ w : List Bool,(∃ z,∀ x,run δ w x=z) ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  classical
  obtain ⟨v,z,resets⟩ := sync
  by_cases move : ∃ a,δ a z≠z
  · exact oneCluster (rank_two_one_cycle δ v z resets move rank2)
  · push Not at move
    obtain ⟨w,ok,cost⟩ := SinkSquare.sink_square δ z large move ⟨v,z,resets⟩
    exact ⟨w,⟨z,ok⟩,cost⟩

#print axioms binary_square_of_one_cluster
end Cerny63.BinarySquareBridge
