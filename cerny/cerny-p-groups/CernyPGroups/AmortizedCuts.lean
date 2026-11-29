import CernyPGroups.ExpansionPrice

/-! An expensive cardinality can borrow the saving at the next cardinality.
Midpoints of each physical word may visit arbitrary subsets. -/
namespace Cerny71.AmortizedCuts
open LivePairs53 (run)
open Cerny57.RelativeCut (pull run_append)
variable {A Q : Type} [Fintype Q] [DecidableEq Q]

def Grows (δ : A → Q → Q) (S : Finset Q) (L : ℕ) :=
  ∃ u : List A, u.length ≤ L ∧ S.card < (pull δ u S).card

theorem money (δ : A → Q → Q) {n D : ℕ} (hn : Fintype.card Q = n)
    (large : 2 ≤ n) (diam : 2*D ≤ n) (Bad : ℕ → Prop)
    (apart : ∀ k, Bad k → ¬ Bad (k+1)) (last : ¬ Bad (n-1))
    (price : ∀ S : Finset Q, 2 ≤ S.card → S.card < n →
      (¬ Bad S.card → Grows δ S (D+1)) ∧ Grows δ S (D+n-1))
    (sync : ∃ w : List A, ∃ z, ∀ x, run δ w x = z) :
    ∃ w : List A, ∃ z, w.length ≤ (n-1)^2 ∧ ∀ x, run δ w x = z := by
  classical
  have solve (m : ℕ) : ∀ S : Finset Q, n-S.card=m → 2≤S.card →
      ∃ w : List A, w.length ≤ (n-S.card)*n ∧ ∀ x, run δ w x ∈ S := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hm hs
      have sc := Finset.card_le_univ S
      by_cases full : S.card = n
      · have eq := Finset.eq_univ_of_card S (full.trans hn.symm)
        exact ⟨[],by simp, by simp [eq]⟩
      have less : S.card < n := by omega
      have advance (v : List A) (rise : S.card < (pull δ v S).card)
          (paid : v.length ≤ ((pull δ v S).card-S.card)*n) :
          ∃ w : List A, w.length ≤ (n-S.card)*n ∧ ∀ x, run δ w x ∈ S := by
        have ts := Finset.card_le_univ (pull δ v S)
        obtain ⟨u,len,hit⟩ := ih (n-(pull δ v S).card) (by omega) (pull δ v S) rfl (by omega)
        refine ⟨u++v,?_,fun x ↦ ?_⟩
        · have plus : (n-(pull δ v S).card)+((pull δ v S).card-S.card)=n-S.card := by omega
          simpa only [List.length_append,←Nat.add_mul,plus] using Nat.add_le_add len paid
        · rw [run_append]
          exact (Cerny57.RelativeCut.mem_pull ..).mp (hit x)
      by_cases bad : Bad S.card
      · obtain ⟨v,hv,rise⟩ := (price S hs less).2
        let T := pull δ v S
        by_cases big : S.card + 2 ≤ T.card
        · apply advance v rise
          have h : 2 ≤ T.card-S.card := by omega
          have := Nat.mul_le_mul_right n h
          change v.length ≤ (T.card-S.card)*n
          omega
        · have ht : T.card = S.card+1 := by dsimp [T] at *; omega
          have tl : T.card < n := by
            have : S.card ≠ n-1 := fun e ↦ last (e ▸ bad)
            omega
          have good : ¬Bad T.card := ht ▸ apart _ bad
          obtain ⟨u,hu,up⟩ := (price T (by omega) tl).1 good
          have agree : pull δ (u++v) S = pull δ u T := by
            ext x
            simp [T,run_append]
          apply advance (u++v)
          · rw [agree]; omega
          · rw [agree,List.length_append]
            have h : 2 ≤ (pull δ u T).card-S.card := by omega
            have := Nat.mul_le_mul_right n h
            omega
      · obtain ⟨v,hv,rise⟩ := (price S hs less).1 bad
        apply advance v rise
        have h : 1 ≤ (pull δ v S).card-S.card := by omega
        have := Nat.mul_le_mul_right n h
        omega
  obtain ⟨w,z,flat⟩ := sync
  obtain ⟨v,short,x,_,y,_,ne,hit⟩ := Cerny63.FixedReturn.short_singular δ Finset.univ []
    (by simp) (by simpa [hn] using (show 1 < n by omega)) ⟨w,z,fun x _ ↦ flat x⟩
  simp only [List.append_nil,Finset.card_univ,Nat.sub_self,Nat.zero_add] at short hit
  let t := run δ v x
  have two : 1 < (pull δ v {t}).card := Finset.one_lt_card.mpr
    ⟨x,by simp [t],y,by simp [t,hit],ne⟩
  obtain ⟨u,len,hit'⟩ := solve _ (pull δ v {t}) rfl two
  refine ⟨u++v,t,?_,fun x ↦ by simpa [run_append] using hit' x⟩
  have m := Nat.mul_le_mul_right n (show n-(pull δ v {t}).card ≤ n-2 by omega)
  have id : (n-2)*n+1=(n-1)^2 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le large
    simp only [Nat.add_sub_cancel_left]
    have h : 2+a-1=a+1 := by omega
    rw [h]
    ring
  rw [List.length_append,←id]
  omega

end Cerny71.AmortizedCuts
#print axioms Cerny71.AmortizedCuts.money
