import Mathlib
import CernyPGroups.LivePairs

namespace Cerny57.RelativeCut
open LivePairs53
variable {Q K : Type} [Fintype Q] [DecidableEq Q]

def pull (δ : K → Q → Q) (w : List K) (G : Finset Q) : Finset Q :=
  Finset.univ.filter fun y => run δ w y ∈ G

def mass (R G : Finset Q) : Nat := (R ∩ G).card

omit [Fintype Q] [DecidableEq Q] in
theorem run_append (δ : K → Q → Q) (u v : List K) (q : Q) :
    run δ (u++v) q = run δ v (run δ u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih _

@[simp] theorem mem_pull (δ : K → Q → Q) (w : List K) (G : Finset Q) (q : Q) :
    q ∈ pull δ w G ↔ run δ w q ∈ G := by simp [pull]

/-- A checked, possibly non-maximal piece of the true global backward
frontier for a fixed target and remaining suffix length. -/
def GoodBy (δ : K → Q → Q) (q : Q) (B : Nat) (G : Finset Q) :=
  ∃ v : List K, v.length ≤ B ∧ ∀ y ∈ G, run δ v y = q

theorem good_prepend (δ : K → Q → Q) (q : Q) {G H : Finset Q} {B : Nat}
    (good : GoodBy δ q B G) (w : List K) (safe : H ⊆ pull δ w G) :
    GoodBy δ q (B+w.length) H := by
  obtain ⟨v,hv,hit⟩ := good
  refine ⟨w++v,by simp; omega,?_⟩
  intro y hy
  rw [run_append]
  exact hit _ ((mem_pull ..).mp (safe hy))

omit [Fintype Q] in
private theorem end_subset (R G : Finset Q) (he : ¬mass R G < R.card) : R ⊆ G := by
  have h : R∩G = R := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by simpa [mass] using he)
  exact (Finset.inter_eq_left.mp h)

/-- Forward cut p, actual growing end-to-end blocks, and a set-dependent
remaining credit. The universally quantified test applies only to backward
frontiers certified reachable within the budget already spent. No condition
is imposed on the intermediate letters of a block or on its effect outside R. -/
theorem budget (δ : K → Q → Q) (p : List K) (R : Finset Q)
    (forward : ∀ x, run δ p x ∈ R) (q : Q) (B : Nat) (credit : Finset Q → Nat)
    (step : ∀ G, GoodBy δ q (B-credit G) G → credit G ≤ B → mass R G < R.card →
      ∃ (e : List K) (H : Finset Q), H ⊆ pull δ e G ∧ mass R G < mass R H ∧
        credit H + e.length ≤ credit G)
    (G₀ : Finset Q) (h₀ : GoodBy δ q (B-credit G₀) G₀) (c₀ : credit G₀ ≤ B) :
    ∃ z : List K, z.length ≤ p.length+B ∧ ∀ x, run δ z x = q := by
  have solve (r : Nat) : ∀ G, r = R.card - mass R G → GoodBy δ q (B-credit G) G → credit G ≤ B →
      ∃ v : List K, v.length ≤ B ∧ ∀ y ∈ R, run δ v y = q := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro G rank gd cg
      by_cases live : mass R G < R.card
      · obtain ⟨e,H,safe,grow,paid⟩ := step G gd cg live
        have found := good_prepend δ q gd e safe
        have cheaper : credit H ≤ B := by omega
        have actual : GoodBy δ q (B-credit H) H := by
          obtain ⟨v,hv,hits⟩ := found
          exact ⟨v,by omega,hits⟩
        exact ih (R.card-mass R H) (by omega) H rfl actual cheaper
      · obtain ⟨v,hv,hits⟩ := gd
        exact ⟨v,by omega,fun y hy => hits y (end_subset R G live hy)⟩
  obtain ⟨v,hv,hits⟩ := solve _ G₀ rfl h₀ c₀
  exact ⟨p++v,by simpa using hv,fun x => (run_append δ p v x).trans (hits _ (forward x))⟩

/-- Repeat a real input block j times, retaining its real letter length. -/
def powerWord (c : List K) : Nat → List K
  | 0 => []
  | j+1 => powerWord c j ++ c

@[simp] theorem power_len (c : List K) (j : Nat) :
    (powerWord c j).length = j*c.length := by
  induction j with
  | zero => simp [powerWord]
  | succ j ih => simp [powerWord,ih,Nat.succ_mul]

/-- Actual number of hits for each landing state across the tested phases.
This includes all states outside the true prefix image R. -/
def profile (δ : K → Q → Q) (c : List K) (G : Finset Q) (m : Nat) (y : Q) : Nat :=
  ∑ j ∈ Finset.range m, if run δ (powerWord c j) y ∈ G then 1 else 0

theorem profile_sum (δ : K → Q → Q) (R G : Finset Q) (e c : List K) (m : Nat) :
    ∑ j ∈ Finset.range m, mass R (pull δ (e++powerWord c j) G) =
    ∑ x ∈ R, profile δ c G m (run δ e x) := by
  classical
  unfold profile
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have z : R ∩ pull δ (e++powerWord c j) G =
      R.filter fun x => run δ (powerWord c j) (run δ e x) ∈ G := by
    ext x
    simp [run_append]
  rw [mass,z,Finset.card_filter]

/-- A block may leave R completely. Its complete external landing profile
still forces some strictly growing phase when the average is high enough and
the phases are not all equal to the old mass. No transience restriction. -/
theorem phase_gain (δ : K → Q → Q) (R G : Finset Q) (e c : List K) (m : Nat)
    (average : m * mass R G ≤ ∑ x ∈ R, profile δ c G m (run δ e x))
    (variation : ∃ j < m, mass R (pull δ (e++powerWord c j) G) ≠ mass R G) :
    ∃ j < m, mass R G < mass R (pull δ (e++powerWord c j) G) ∧
      (e++powerWord c j).length = e.length+j*c.length := by
  classical
  rw [←profile_sum] at average
  by_contra no
  push Not at no
  have bound (j : Nat) (hj : j ∈ Finset.range m) :
      mass R (pull δ (e++powerWord c j) G) ≤ mass R G := by
    by_contra! hit
    exact no j (Finset.mem_range.mp hj) hit (by simp)
  obtain ⟨k,hk,hne⟩ := variation
  have sumlt := Finset.sum_lt_sum bound ⟨k, Finset.mem_range.mpr hk,
    lt_of_le_of_ne (bound k (Finset.mem_range.mpr hk)) hne⟩
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sumlt
  exact (not_lt_of_ge average) (by simpa using sumlt)

#print axioms budget
#print axioms profile_sum
#print axioms phase_gain
end Cerny57.RelativeCut
