import CernyPGroups.ShortLoops

/-! A literal short excursion returning to a prescribed subset, and the full
cost of inverse expansion using a single such excursion and bounded rotations. -/
namespace Cerny63.FixedReturn
open LivePairs53 (run)
open Cerny57.RelativeCut (run_append)
variable {Q A : Type} [Fintype Q] [DecidableEq Q]

theorem short_singular (δ : A → Q → Q) (I : Finset Q) (v : List A)
    (entrance : ∀ x,run δ v x∈I) (large : 1<I.card)
    (sync : ∃ w z, ∀ x ∈ I, run δ w x=z) :
    ∃ u : List A, u.length  ≤  Fintype.card Q-I.card+1 ∧
      ∃ x∈I, ∃ y∈I, x≠y ∧ run δ (u++v) x=run δ (u++v) y := by
  obtain ⟨u,hu,x,hx,y,hy,ne,e⟩ := Cerny59.ShortLoops.decoder_collision δ I
    (fun x ↦ ⟨run δ v x,entrance x⟩) large sync
  exact ⟨u,hu,x,hx,y,hy,ne,by simpa only [run_append] using congrArg Subtype.val e⟩

variable (δ : A → Q → Q) (I : Finset Q)

def pre (w : List A) (S : Finset Q) := I.filter fun x ↦ run δ w x ∈ S

omit [Fintype Q] in
private theorem pre_append (u w : List A) (closed : ∀ x∈I, run δ u x ∈ I) (S : Finset Q) :
    pre δ I (u++w) S=pre δ I u (pre δ I w S) := by
  ext x
  simp only [pre,Finset.mem_filter,run_append]
  exact ⟨fun ⟨hx,hw⟩ ↦ ⟨hx,closed x hx,hw⟩,fun ⟨hx,_,hw⟩ ↦ ⟨hx,hw⟩⟩

omit [Fintype Q] in
theorem grow_to_full (target : Q) (L : ℕ)
    (grow : ∀ S⊆I, 0<S.card → S.card<I.card →
      ∃ k : List A, k.length ≤ L ∧ (∀x∈I,run δ k x∈I) ∧ S.card < (pre δ I k S).card)
    (w : List A) (pos : 0<(pre δ I w {target}).card) :
    ∃ w' : List A, (∀x∈I,run δ w' x=target) ∧
      w'.length ≤ w.length+(I.card-(pre δ I w {target}).card)*L := by
  let S := pre δ I w {target}
  have sub : S⊆I := Finset.filter_subset _ _
  by_cases eq : S=I
  · refine ⟨w,fun x hx ↦ ?_,by omega⟩
    have mem : x∈S := eq ▸ hx
    exact Finset.mem_singleton.mp (Finset.mem_filter.mp mem).2
  · have small : S.card<I.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    obtain ⟨k,hk,closed,gain⟩ := grow S sub pos small
    have size : (pre δ I (k++w) {target}).card > S.card := by rwa [pre_append δ I k w closed]
    obtain ⟨w',ok,hw'⟩ := grow_to_full target L grow (k++w) (by omega)
    refine ⟨w',ok,?_⟩
    have diff : (I.card-(pre δ I (k++w) {target}).card)+1  ≤  I.card-S.card := by omega
    have cost := Nat.mul_le_mul_right L diff
    rw [Nat.add_mul,one_mul] at cost
    simp only [List.length_append] at hw'
    change w'.length ≤ w.length+(I.card-S.card)*L
    omega
termination_by I.card-(pre δ I w {target}).card
decreasing_by change I.card-(pre δ I (k++w) {target}).card < I.card-S.card; omega

omit [Fintype Q] in
/-- `rotate` is a checkable inverse-expansion condition for the *fixed*
literal return word F.  Both copies of the entrance and all rotations are paid. -/
theorem priced_fixed_return (v F : List A) (p : A)
    (enters : ∀x,run δ v x∈I)
    (returns : ∀x∈I,run δ F x∈I) (rot : ∀x∈I,δ p x∈I)
    (merge : ∃x∈I, ∃y∈I, x≠y ∧ run δ F x=run δ F y)
    (rotate : ∀ S⊆I, 0<S.card → S.card<I.card →
      ∃ j  ≤  I.card-1, S.card<(pre δ I (F++List.replicate j p) S).card) :
    ∃ w : List A, (∃z,∀x,run δ w x=z) ∧
      w.length ≤ v.length+F.length+(I.card-2)*(F.length+(I.card-1)) := by
  obtain ⟨x,hx,y,hy,ne,e⟩ := merge
  let z := run δ F x
  have two : 1<(pre δ I F {z}).card := Finset.one_lt_card.mpr
    ⟨x,Finset.mem_filter.mpr ⟨hx,by simp [z]⟩,
     y,Finset.mem_filter.mpr ⟨hy,by simpa [z] using e.symm⟩,ne⟩
  have closed (j : ℕ) (q : Q) (hq : q∈I) : run δ (List.replicate j p) q∈I := by
    induction j generalizing q with
    | zero => exact hq
    | succ j ih => rw [List.replicate_succ]; exact ih (δ p q) (rot q hq)
  obtain ⟨w,ok,cost⟩ := grow_to_full δ I z (F.length+(I.card-1)) (fun S sub pos small ↦ by
    obtain ⟨j,hj,up⟩ := rotate S sub pos small
    exact ⟨F++List.replicate j p,by simpa using hj,
      fun q hq ↦ by rw [run_append]; exact closed j _ (returns q hq),up⟩) F (by omega)
  refine ⟨v++w,⟨z,fun q ↦ by rw [run_append]; exact ok _ (enters q)⟩,?_⟩
  have mono := Nat.mul_le_mul_right (F.length+(I.card-1))
    (show I.card-(pre δ I F {z}).card ≤ I.card-2 by omega)
  simp only [List.length_append]
  omega

private theorem price_square {n m h k : ℕ} (large : 2 ≤ m) (sub : m ≤ n)
    (hv : h ≤ n-m) (hk : k ≤ n-m+1+h) :
    h+k+(m-2)*(k+(m-1)) ≤ (n-1)^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le sub
  have hv' : h ≤ l := by omega
  have hk' : k ≤ l+1+h := by omega
  have hm : 2+t-2=t := by omega
  have hp : 2+t-1=t+1 := by omega
  have hn : 2+t+l-1=t+l+1 := by omega
  rw [hm,hp,hn]
  have kc : k ≤ l+1+l := by omega
  calc
    h+k+t*(k+(t+1))  ≤  l+(l+1+l)+t*((l+1+l)+(t+1)) := by gcongr
    _  ≤  _ := by cases l <;> nlinarith

/-- Complete square budget whenever the fixed real return supports all the needed
inverse expansions by at most m-1 copies of the physical rotation key. -/
theorem square_with_rotation_test (v : List A) (p : A)
    (large : 1<I.card) (short : v.length ≤  Fintype.card Q-I.card)
    (enters : ∀ x,run δ v x∈I) (rot : ∀x∈I,δ p x∈I)
    (sync : ∃ w z, ∀ x∈I,run δ w x=z)
    (test : ∀ u : List A, u.length ≤ Fintype.card Q-I.card+1 →
      (∃x∈I,∃y∈I,x≠y ∧ run δ (u++v) x=run δ (u++v) y) →
      ∀ S⊆I, 0<S.card → S.card<I.card → ∃ j  ≤  I.card-1,
        S.card<(pre δ I ((u++v)++List.replicate j p) S).card) :
    ∃ w : List A, (∃ z, ∀x,run δ w x=z) ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  obtain ⟨u,hu,merge⟩ := short_singular δ I v enters large sync
  obtain ⟨w,reset,hw⟩ := priced_fixed_return δ I v (u++v) p enters
    (fun x _ ↦ by rw [run_append]; exact enters _) rot merge (test u hu merge)
  exact ⟨w,reset,hw.trans (price_square large (Finset.card_le_univ I) short
    (by simpa only [List.length_append] using Nat.add_le_add_right hu v.length))⟩

#print axioms square_with_rotation_test
#print axioms short_singular
#print axioms priced_fixed_return
end Cerny63.FixedReturn
