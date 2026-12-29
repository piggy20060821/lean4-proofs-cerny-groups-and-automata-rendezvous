/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import CernyPGroups.FastPrice
import CernyPGroups.LongPrice

/-!
# A reproof of John Thompson's reset bound for transitive p-group actions

Thompson's 'Cerny.PGroup.reset_bound_of_pgroup_action' proves this bound, including
the nonregular case, in his formalization dated 30 November 2026.
https://github.com/empath-nirvana/cerny-regular-clusters/blob/6ada23b4160cb8664a949b4fc0df6e8fb6845185/Cerny/Historical/PGroup/Extension.lean#L304-L325

The proof below uses this project's earlier orbit and extension lemmas.
Its floor expression equals Thompson's bound because p divides the degree.
-/
namespace Cerny71.TransitiveCost
open LivePairs53 (run)
open Cerny57.RelativeCut (pull mass run_append)
open Cerny57.SuffixLibrary (column seedSpace short_library)
open Finset
variable {A G Q : Type} [Group G] [Fintype G] [Fintype Q] [DecidableEq Q]
    [MulAction G Q] {p : ℕ} [Fact p.Prime]

omit [DecidableEq Q] in
private theorem orbit_total {R : Type} [AddCommMonoid R]
    (trans : ∀ x y : Q, ∃ g : G, g • x = y) (f : Q → R) (x : Q) :
    Fintype.card Q • (∑ g : G, f (g • x)) = Fintype.card G • (∑ y : Q, f y) := by
  have same (y : Q) : ∑ g : G, f (g • y) = ∑ g : G, f (g • x) := by
    obtain ⟨h,rfl⟩ := trans x y
    simpa only [Equiv.coe_mulRight, mul_smul] using
      (Equiv.sum_comp (Equiv.mulRight h) (fun g ↦ f (g • x)))
  have each (g : G) : ∑ y : Q, f (g • y) = ∑ y : Q, f y :=
    Equiv.sum_comp (MulAction.toPerm g) f
  calc
    _ = ∑ y : Q, ∑ g : G, f (g • y) := by simp only [same, sum_const, card_univ]
    _ = ∑ g : G, ∑ y : Q, f (g • y) := sum_comm
    _ = _ := by simp only [each, sum_const, card_univ]

theorem quick (δ : A → Q → Q) (v : G → List A) (D : ℕ)
    (lengths : ∀ g, (v g).length ≤ D) (acts : ∀ g x, run δ (v g) x = g • x)
    (hG : IsPGroup p G) (trans : ∀ x y : Q, ∃ g : G, g • x = y)
    (a : A) (missing : ∃ y, ∀ x, δ a x ≠ y)
    (S : Finset Q) (good : ¬ p ∣ S.card) :
    ∃ w : List A, w.length ≤ D+1 ∧ S.card < (pull δ w S).card := by
  classical
  let c (y : Q) := (univ.filter fun x ↦ δ a x=y).card
  let b (g : G) := ∑ y ∈ S, c (g • y)
  have total : ∑ y, c y = Fintype.card Q := by
    simpa [c] using sum_card_fiberwise_eq_card_filter (univ : Finset Q) univ (δ a)
  have av : ∑ g, b g = ∑ _g : G, S.card := by
    dsimp [b]
    rw [Finset.sum_comm]
    have row (y : Q) : ∑ g : G, c (g • y) = Fintype.card G := by
      have a := orbit_total trans c y
      rw [total,smul_eq_mul,smul_eq_mul,mul_comm (Fintype.card G)] at a
      let : Nonempty Q := ⟨y⟩
      exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos a
    simp [row, Nat.mul_comm]
  let z (y : Q) : ZMod p := (c y : ZMod p)-1
  have nz : z ≠ 0 := by
    obtain ⟨y,hy⟩ := missing
    have cy : c y=0 := by simp [c,hy]
    intro e
    have h := congrFun e y
    simp [z,cy] at h
  obtain ⟨t,ht⟩ := Cerny71.ModularOrbit.detects hG
    trans S good z nz
  have diff : b t ≠ S.card := by
    intro eq
    apply ht
    change (∑ y ∈ S, ((c (t • y) : ZMod p)-1))=0
    simp only [sum_sub_distrib,←Nat.cast_sum,sum_const,nsmul_eq_mul,mul_one]
    change (b t : ZMod p) - S.card = 0
    rw [eq,sub_self]
  obtain ⟨g,up⟩ : ∃ g, S.card < b g := by
    by_contra! small
    have lt := Finset.sum_lt_sum (s:=univ) (fun g _ ↦ small g)
      ⟨t,mem_univ t,lt_of_le_of_ne (small t) diff⟩
    exact lt.ne av
  refine ⟨a :: v g⁻¹, by simpa using Nat.add_le_add_right (lengths g⁻¹) 1,?_⟩
  have count' (y : Q) : c (g • y) = (univ.filter fun x ↦ g⁻¹ • δ a x=y).card := by
    dsimp [c]
    apply congrArg Finset.card
    ext x
    simp [inv_smul_eq_iff]
  have eq : b g = (pull δ (a :: v g⁻¹) S).card := by
    dsimp [b]
    simp only [count',sum_card_fiberwise_eq_card_filter]
    congr 1
    ext x
    simp [run,acts]
  exact eq ▸ up

theorem slow (δ : A → Q → Q) (v : G → List A) (D : ℕ)
    (short : ∀ j, (v j).length ≤ D) (acts : ∀ g x, run δ (v g) x = g • x)
    (trans : ∀ x y : Q, ∃ g : G, g • x = y)
    (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x=q)
    (S : Finset Q) (non : S.Nonempty) (small : S.card < Fintype.card Q) :
    ∃ w : List A, w.length ≤ D + Fintype.card Q - 1 ∧ S.card < (pull δ w S).card := by
  classical
  obtain ⟨y,hy⟩ := non
  have num : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast (show 0<Fintype.card Q by omega)
  let ρ : ℝ := S.card / Fintype.card Q
  have center : (Fintype.card Q : ℝ)*ρ=S.card := by
    dsimp [ρ]; field_simp
  have lt : ρ < 1 := by
    apply (div_lt_iff₀ num).mpr
    simpa using (show (S.card : ℝ) < Fintype.card Q by exact_mod_cast small)
  have average (x : Q) : 0 ≤ ∑ j : G, (1 : ℝ) * column δ S ρ (v j) x := by
    let f : Q → ℝ := fun q ↦ (if q ∈ S then 1 else 0) - ρ
    have base : ∑ y : Q, f y = 0 := by
      simp [f, sum_sub_distrib, center]
    have rel := orbit_total trans f x
    rw [base,smul_zero,nsmul_eq_mul] at rel
    have z := (mul_eq_zero.mp rel).resolve_left num.ne'
    simpa only [f,column,acts,one_mul] using z.ge
  obtain ⟨w,q,hq⟩ := sync
  obtain ⟨j,moves⟩ := trans q y
  have hj : run δ (v j) q = y := (acts j q).trans moves
  have full : pull δ (w++v j) S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Cerny57.RelativeCut.mem_pull,run_append,hq,hj]
    exact hy
  have long : ((Finset.univ : Finset Q).card : ℝ)*ρ < mass (Finset.univ : Finset Q) (pull δ (w++v j) S) := by
    rw [full,mass,Finset.inter_self,Finset.card_univ,center]
    exact_mod_cast small
  obtain ⟨u,i,_,cost,more⟩ := short_library δ Finset.univ S ρ v D short
    (fun _ ↦ 1) (by simp) average ⟨w,j,long⟩
  have nz : column δ S ρ (v j) ≠ 0 := by
    intro eq
    have atq := congrFun eq q
    simp [column,hj,hy] at atq
    linarith
  have inside : Submodule.span ℝ {column δ S ρ (v j)} ≤
      seedSpace (F:=ℝ) (fun k ↦ column δ S ρ (v k)) := by
    apply Submodule.span_mono
    exact Set.singleton_subset_iff.mpr ⟨j,rfl⟩
  have rank := Submodule.finrank_mono inside
  rw [finrank_span_singleton nz] at rank
  have npos : 0 < Fintype.card Q := by omega
  refine ⟨u++v i,by omega,?_⟩
  rw [Finset.card_univ,center,mass,Finset.univ_inter] at more
  exact_mod_cast more

def spent (n D p k : ℕ) := (k-2)*(D+1) + ((k-1)/p)*(n-2)

private theorem pay {n k t D c p : ℕ} (low : 2 ≤ k) (lt : k < t)
    (hc : c ≤ D+1 + if p ∣ k then n-2 else 0) :
    c + spent n D p k ≤ spent n D p t := by
  have plus : (k-1)/p + (if p ∣ k then 1 else 0) ≤ (t-1)/p := by
    have next : k/p = (k-1)/p + if p ∣ k then 1 else 0 := by
      have h := Nat.succ_div (a:=k-1) (b:=p)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    rw [← next]
    exact Nat.div_le_div_right (by omega)
  have a := Nat.mul_le_mul_right (D+1) (show (k-2)+1 ≤ t-2 by omega)
  have b := Nat.mul_le_mul_right (n-2) plus
  rw [Nat.add_mul, Nat.one_mul] at a
  rw [Nat.add_mul] at b
  unfold spent
  by_cases h : p ∣ k
  · simp only [ite_eq_left h,Nat.one_mul] at b hc
    omega
  · simp only [ite_eq_right h,Nat.zero_mul,Nat.add_zero] at b hc
    omega

theorem budget (δ : A → Q → Q) (D : ℕ) (hG : IsPGroup p G)
    (trans : ∀ x y : Q, ∃ g : G, g • x = y)
    (realize : ∀ g : G, ∃ v : List A, v.length ≤ D ∧ ∀ x, run δ v x = g • x)
    (large : 2 ≤ Fintype.card Q)
    (sync : ∃ w : List A, ∃ q, ∀ x, run δ w x=q) :
    ∃ w : List A, ∃ z, w.length ≤ 1+(Fintype.card Q-2)*(D+1+(Fintype.card Q-1)/p)
      ∧ ∀ x, run δ w x = z := by
  classical
  let n := Fintype.card Q
  choose v len acts using realize
  obtain ⟨a,y,missing⟩ := FastPrice.singular δ large sync
  have solve (m : ℕ) : ∀ S : Finset Q, n-S.card=m → 2≤S.card →
      ∃ w : List A, w.length + spent n D p S.card ≤ spent n D p n ∧
        ∀ x, run δ w x ∈ S := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hm hs
      have sc : S.card ≤ n := Finset.card_le_univ S
      by_cases full : S.card = n
      · have eq := Finset.eq_univ_of_card S full
        exact ⟨[], by simp [full], by simp [eq]⟩
      have less : S.card < n := by omega
      have step : ∃ u : List A, u.length ≤ D+1 + (if p ∣ S.card then n-2 else 0)
          ∧ S.card < (pull δ u S).card := by
        by_cases bad : p ∣ S.card
        · obtain ⟨u,hu,up⟩ := slow δ v D len acts trans sync S (Finset.card_pos.mp (by omega)) less
          rw [ite_eq_left bad]
          exact ⟨u,by unfold n;omega,up⟩
        rw [ite_eq_right bad,Nat.add_zero]
        exact quick δ v D len acts hG trans a ⟨y,missing⟩ S bad
      obtain ⟨u,cost,up⟩ := step
      obtain ⟨w,c,hit⟩ := ih (n-(pull δ u S).card) (by omega) (pull δ u S) rfl (by omega)
      refine ⟨w++u,?_,?_⟩
      · have payStep := pay (p:=p) (n:=n) (D:=D) hs up cost
        rw [List.length_append]
        omega
      intro x
      rw [run_append]
      exact (Cerny57.RelativeCut.mem_pull ..).mp (hit x)
  obtain ⟨w,z,flat⟩ := sync
  obtain ⟨u,short,x,_,y,_,ne,hit⟩ := Cerny63.FixedReturn.short_singular δ Finset.univ []
    (by simp) (by simpa using (show 1 < Fintype.card Q by omega)) ⟨w,z,fun x _ ↦ flat x⟩
  simp only [List.append_nil,Finset.card_univ,Nat.sub_self,Nat.zero_add] at short hit
  let t := run δ u x
  have two : 1 < (pull δ u {t}).card := Finset.one_lt_card.mpr
    ⟨x,by simp [t],y,by simp [t,hit],ne⟩
  obtain ⟨b,c,hit'⟩ := solve _ (pull δ u {t}) rfl two
  refine ⟨b++u,t,?_,fun x ↦ by simpa [run_append] using hit' x⟩
  have id : (n-2)*(D+1+(n-1)/p) = spent n D p n := by unfold spent;ring
  change (b++u).length ≤ 1+(n-2)*(D+1+(n-1)/p)
  rw [id,List.length_append]
  omega

#print axioms budget
end Cerny71.TransitiveCost
