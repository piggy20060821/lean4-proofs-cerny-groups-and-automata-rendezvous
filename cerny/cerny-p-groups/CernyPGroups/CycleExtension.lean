import CernyPGroups.FunctionalCharpoly
import CernyPGroups.PhysicalPencil
import CernyPGroups.AnchorCharpoly
import CernyPGroups.AnnularShape
import CernyPGroups.SupportDynamics

/-! Relative expansion on a physical cycle, with the true decoder word charged later. -/
namespace Cerny64.CycleExtension
open LivePairs53 (run)
open Cerny57.RelativeCut (run_append)
open Cerny63.FixedReturn (pre)
open Cerny64.SupportDynamics
open Cerny64.PhysicalPencil
open Function
open scoped BigOperators
variable {Q A : Type} [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]

theorem relative (δ : A → Q → Q) (a : A) {m e : ℕ} (hm : 0 < m) (c : Fin m ↪ Q)
    (step : ∀ i, δ a (c i) = c (finRotate m i))
    (lands : ∀ x, ∃ i, (δ a)^[e] x = c i)
    (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x = q)
    (S : Finset Q) (hs : S ⊆ core c) (pos : 0 < S.card) (small : S.card < (core c).card) :
    ∃ u : List A, u.length ≤ Fintype.card Q ∧
      S.card < (pre δ (core c) (u ++ List.replicate e a) S).card := by
  let : NeZero m := ⟨hm.ne'⟩
  let z := c ⟨0,hm⟩
  let t := Fintype.card Q - m
  have hmn : m ≤ Fintype.card Q := by simpa using Fintype.card_le_of_injective c c.injective
  have size : Fintype.card Q = t + m := by dsimp [t]; omega
  have eq := (Cerny64.Anchor.table_charpoly z (δ a)).symm.trans
    (Cerny64.FunctionalCharpoly.one_cluster (δ a) hm c step lands)
  have shape (j : ℕ) (hj : j ≤ Fintype.card (Cerny64.Anchor.J z)) :=
    Cerny64.AnnularShape.coeff_window _ t m eq (show j<t+m by have := card_anchor z; omega)
  let ind : Q → ℚ := fun x ↦ if x∈S then 1 else 0
  let v : Q → ℚ := fun x ↦ ind ((δ a)^[e] x)
  have massEq (u : List A) : count δ (core c) v u =
      ((pre δ (core c) (u ++ List.replicate e a) S).card : ℚ) := by
    simp [count, v, ind, pre, run_append, repeat_run]
  have base : count δ (core c) v [] = S.card := by
    change (∑ x ∈ core c, ind ((δ a)^[e] x)) = _
    rw [rotate_sum (δ a) c step e ind]
    simp [ind,Finset.inter_eq_right.mpr hs]
  have left (u : List A) : count δ (core c) v (a::u) = count δ (core c) v u := by
    simpa [count,run] using rotate_sum (δ a) c step 1 (fun x ↦ v (run δ u x))
  have right (u : List A) : count δ (core c) v (u ++ List.replicate m a) = count δ (core c) v u := by
    simp only [count, run_append, repeat_run, v, level_period (δ a) c step e lands]
  obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
  obtain ⟨i,hi⟩ := (core_mem c).mp (hs hy)
  obtain ⟨w,hw⟩ := hit δ a c step e lands i sync
  have full : count δ (core c) v w = (core c).card := by
    simp [count,v,ind,hw,hi,hy]
  have escape : ∃ w, count δ (core c) v [] < count δ (core c) v w := by
    refine ⟨w,?_⟩
    rw [base,full]
    exact_mod_cast small
  obtain ⟨u,hu,gain⟩ := short_physical δ a z (core c) v t m hm size shape left right escape
  rw [base,massEq] at gain
  exact ⟨u,hu,by exact_mod_cast gain⟩

end Cerny64.CycleExtension
#print axioms Cerny64.CycleExtension.relative
