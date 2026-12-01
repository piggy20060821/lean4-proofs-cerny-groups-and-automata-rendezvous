import Mathlib

namespace Cerny77.ClockCost

inductive Letter | A | H deriving DecidableEq
open Letter

/-- Matrix time is counted chronologically. Each complete gap consists of t
copies of A followed by the next H. -/
def blocks : List ℕ → List Letter
  | [] => []
  | t :: ts => List.replicate t A ++ H :: blocks ts

def spelling (front : ℕ) (ts : List ℕ) (back : ℕ) : List Letter :=
  List.replicate front A ++ H :: blocks ts ++ List.replicate back A

theorem true_word (w : List Letter) :
    (∃ n, w = List.replicate n A) ∨ (∃ f ts b, w = spelling f ts b) := by
  induction w with
  | nil => exact .inl ⟨0,rfl⟩
  | cons c w ih =>
    rcases ih with ⟨n,rfl⟩ | ⟨f,ts,b,rfl⟩ <;> cases c
    · exact .inl ⟨n+1,by simp [List.replicate_succ]⟩
    · exact .inr ⟨0,[],n,by simp [spelling,blocks]⟩
    · exact .inr ⟨f+1,ts,b,by simp [spelling,List.replicate_succ]⟩
    · exact .inr ⟨0,f::ts,b,by simp [spelling,blocks,List.append_assoc]⟩

def badCount (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: ts => (if m ∣ t+1 then 1 else 0) + badCount m ts

theorem blocks_cost (m : ℕ) (ts : List ℕ) :
    m * badCount m ts ≤ (blocks ts).length := by
  induction ts with
  | nil => simp [blocks,badCount]
  | cons t ts ih =>
    by_cases ht : m ∣ t+1
    · have hle := Nat.le_of_dvd (by omega : 0<t+1) ht
      simpa [blocks,badCount,ht,Nat.mul_add] using (by omega :
        m + m * badCount m ts ≤ t + ((blocks ts).length+1))
    · simpa [blocks,badCount,ht] using (by omega :
        m * badCount m ts ≤ t + ((blocks ts).length+1))

variable {X : Type*} [DecidableEq X]

def step (p : X ≃ X) (z : X) (m t : ℕ) (S : Finset X) : Finset X :=
  (if m ∣ t+1 then S.erase z else S).map p.toEmbedding

def run (p : X ≃ X) (z : X) (m : ℕ) : List ℕ → Finset X → Finset X
  | [], S => S
  | t :: ts, S => run p z m ts (step p z m t S)

theorem rank_loss (p : X ≃ X) (z : X) (m : ℕ) (ts : List ℕ) (S : Finset X) :
    S.card ≤ (run p z m ts S).card + badCount m ts := by
  induction ts generalizing S with
  | nil => simp [run,badCount]
  | cons t ts ih =>
    have h := ih (step p z m t S)
    by_cases ht : m ∣ t+1
    · have hstep : S.card ≤ (step p z m t S).card+1 := by
        simp only [step,ite_eq_left ht,Finset.card_map]
        by_cases hz : z ∈ S
        · rw [Finset.card_erase_of_mem hz]; omega
        · simp [Finset.erase_eq_of_notMem hz]
      simp only [run,badCount,ite_eq_left ht]
      omega
    · have hstep : (step p z m t S).card=S.card := by simp [step,ht]
      simp only [run,badCount,ite_eq_right ht,zero_add]
      omega

/-- A zero compressed product forces at least r complete bad gaps in a
genuine key word. Its initial H is an additional paid letter. -/
theorem actual_cost (p : X ≃ X) (z : X) (m f b : ℕ) (ts : List ℕ) (S : Finset X)
    (hz : run p z m ts S = ∅) :
    S.card*m+1 ≤ (spelling f ts b).length := by
  have hc := rank_loss p z m ts S
  simp [hz] at hc
  have hm := Nat.mul_le_mul_left m hc
  have hpay := blocks_cost m ts
  simp only [spelling,List.length_append,List.length_replicate,List.length_cons]
  rw [Nat.mul_comm S.card m]
  omega

/-- Off the distinguished coordinate, a bad step moves toward it in a
strictly descending integer level. -/
theorem repeated_bad (p : X ≃ X) (z : X) (m : ℕ) (hm : 0 < m)
    (level : X → ℕ) (fall : ∀ x, x ≠ z → level (p x) < level x)
    (k : ℕ) (S : Finset X) (bound : ∀ x ∈ S, level x < k) :
    run p z m (List.replicate k (m-1)) S = ∅ := by
  induction k generalizing S with
  | zero =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx; exact (Nat.not_lt_zero _ (bound _ hx))
  | succ k ih =>
    rw [List.replicate_succ]
    apply ih
    intro y hy
    have he : m-1+1=m := by omega
    simp only [step,he,dvd_refl,ite_true,Finset.mem_map,Finset.mem_erase,
      Equiv.toEmbedding_apply] at hy
    obtain ⟨x,⟨hne,hx⟩,rfl⟩ := hy
    have h := fall x hne
    have h' := bound x hx
    omega

def level (r : ℕ) (x : Fin (r+1)) : ℕ := if x.val=0 then 0 else r+1-x.val

theorem falls (r : ℕ) (x : Fin (r+1)) (hx : x ≠ 0) :
    level r (finRotate (r+1) x) < level r x := by
  have xp : x.val ≠ 0 := fun e => hx (Fin.ext e)
  by_cases last : x.val=r
  · have he : x=Fin.last r := Fin.ext last
    rw [he,finRotate_last]
    simp only [level,Fin.val_zero,ite_true,Fin.val_last]
    split <;> omega
  · have hlt : x.val<r := by omega
    obtain ⟨i,hi⟩ := x
    rw [finRotate_of_lt hlt]
    change i ≠ 0 at xp
    simp [level,xp]
    omega

theorem attained (r m : ℕ) (hm : 0 < m) :
    run (finRotate (r+1)) 0 m (List.replicate (r+1) (m-1)) Finset.univ = ∅ ∧
    (spelling 0 (List.replicate (r+1) (m-1)) 0).length = (r+1)*m+1 := by
  constructor
  · apply repeated_bad _ _ _ hm (level r) (falls r)
    intro x _
    unfold level
    split <;> omega
  · have h (k : ℕ) : (blocks (List.replicate k (m-1))).length = k*m := by
      induction k with
      | zero => simp [blocks]
      | succ k ih =>
        rw [List.replicate_succ]
        simp only [blocks,List.length_append,List.length_replicate,List.length_cons,ih]
        rw [Nat.succ_mul]; omega
    simp [spelling,h]

section Weights
variable {K : Type*} [Field K] [DecidableEq K] [Fintype X]

/-- The actual weighted coordinate permutation T diag(c,1,...,1). -/
def weighted (p : X ≃ X) (z : X) (c : K) : (X → K) →ₗ[K] (X → K) where
  toFun v y := (if p.symm y = z then c else 1) * v (p.symm y)
  map_add' v w := by ext y; simp [mul_add]
  map_smul' k v := by ext y; simp [mul_left_comm]

def product (p : X ≃ X) (z : X) (c : ℕ → K) :
    List ℕ → (X → K) →ₗ[K] (X → K)
  | [] => LinearMap.id
  | t::ts => (product p z c ts).comp (weighted p z (c t))

def live (v : X → K) : Finset X := Finset.univ.filter (fun x => v x ≠ 0)

theorem live_step (p : X ≃ X) (z : X) (m t : ℕ) (c : K) (v : X → K)
    (ht : c = 0 ↔ m ∣ t+1) :
    live (weighted p z c v) = step p z m t (live v) := by
  ext y
  simp only [live,Finset.mem_filter,Finset.mem_univ,true_and,step,Finset.mem_map_equiv]
  change ((if p.symm y=z then c else 1)*v (p.symm y) ≠ 0) ↔ _
  by_cases hm : m ∣ t+1 <;> by_cases hz : p.symm y=z <;>
    simp_all [Finset.mem_filter]

theorem live_product (p : X ≃ X) (z : X) (m : ℕ) (c : ℕ → K)
    (hc : ∀ t, c t = 0 ↔ m ∣ t+1) (ts : List ℕ) (v : X → K) :
    live (product p z c ts v) = run p z m ts (live v) := by
  induction ts generalizing v with
  | nil => rfl
  | cons t ts ih =>
    change live (product p z c ts (weighted p z (c t) v)) = _
    rw [ih,live_step p z m t (c t) v (hc t)]
    rfl

theorem linear_lower (p : X ≃ X) (z : X) (m f b : ℕ) (c : ℕ → K)
    (hc : ∀ t, c t = 0 ↔ m ∣ t+1) (ts : List ℕ)
    (hzero : product p z c ts = 0) :
    Fintype.card X*m+1 ≤ (spelling f ts b).length := by
  have ht := live_product p z m c hc ts (fun _ => 1)
  have hz : run p z m ts Finset.univ = ∅ := by simpa [hzero,live] using ht.symm
  simpa using actual_cost p z m f b ts Finset.univ hz

theorem linear_attained (r m : ℕ) (hm : 0 < m) (c : ℕ → K)
    (hc : ∀ t, c t = 0 ↔ m ∣ t+1) :
    product (finRotate (r+1)) 0 c (List.replicate (r+1) (m-1)) = 0 ∧
    (spelling 0 (List.replicate (r+1) (m-1)) 0).length = (r+1)*m+1 := by
  refine ⟨?_,(attained r m hm).2⟩
  apply LinearMap.ext
  intro v
  ext x
  have hx := live_product (finRotate (r+1)) 0 m c hc (List.replicate (r+1) (m-1)) v
  have bound : ∀ x ∈ live v, level r x < r+1 := by
    intro i _; unfold level; split <;> omega
  rw [repeated_bad (finRotate (r+1)) 0 m hm _ (falls r) _ _ bound] at hx
  by_contra hh
  have hmem : x ∈ live (product (finRotate (r+1)) 0 c (List.replicate (r+1) (m-1)) v) := by
    simpa [live] using hh
  simp [hx] at hmem

/-- The first clock contributes 1 or ζ, the second clock contributes
0 or −ζ. Thus the nonzero values are 1, ζ and 1−ζ. -/
def clockScalar (ζ : K) (p q t : ℕ) : K :=
  1 + (if p ∣ t+1 then ζ-1 else 0) + (if q ∣ t+1 then -ζ else 0)

omit [DecidableEq K] in
theorem clock_zero (ζ : K) (hz : ζ ≠ 0) (ho : ζ ≠ 1)
    (p q t : ℕ) (cp : p.Coprime q) :
    clockScalar ζ p q t = 0 ↔ p*q ∣ t+1 := by
  have hiff : p*q ∣ t+1 ↔ p ∣ t+1 ∧ q ∣ t+1 := by
    constructor
    · intro h; exact ⟨dvd_trans (dvd_mul_right p q) h,dvd_trans (dvd_mul_left q p) h⟩
    · rintro ⟨hp,hq⟩; exact cp.mul_dvd_of_dvd_of_dvd hp hq
  rw [hiff]
  by_cases hp : p ∣ t+1 <;> by_cases hq : q ∣ t+1 <;>
    simp [clockScalar,hp,hq,hz,ne_comm]; grind

omit [DecidableEq K] in
/-- Every nonzero clock readout is a sixth root of unity. -/
theorem clock_values (ζ : K) (he : ζ^2-ζ+1=0) (p q t : ℕ) :
    clockScalar ζ p q t = 0 ∨ (clockScalar ζ p q t)^6=1 := by
  have pow : ζ^6=1 := by linear_combination (ζ+1)*(ζ^3-1)*he
  have inv : (1-ζ)^6=1 := by linear_combination (ζ^4-5*ζ^3+9*ζ^2-6*ζ)*he
  by_cases hp : p ∣ t+1 <;> by_cases hq : q ∣ t+1 <;>
    simp [clockScalar,hp,hq,sub_eq_add_neg] at * <;> grind

end Weights

section Carrier
variable {V Y : Type*}

def read (a h : V → V) : List Letter → V → V
  | [], x => x
  | A :: w, x => read a h w (a x)
  | H :: w, x => read a h w (h x)

theorem read_append (a h : V → V) (v w : List Letter) (x : V) :
    read a h (v++w) x = read a h w (read a h v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons i u ih => cases i <;> apply ih

theorem read_replicate (a h : V → V) (n : ℕ) (x : V) :
    read a h (List.replicate n A) x = (a^[n]) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,Function.iterate_succ_apply]; exact ih (a x)

variable {K : Type*} [Field K] {X : Type*} [DecidableEq X]

theorem compressed_read (a h : V → V) (j : (X → K) → V)
    (p : X ≃ X) (z : X) (c : ℕ → K)
    (between : ∀ t y, h ((a^[t]) (j y)) = j (weighted p z (c t) y))
    (ts : List ℕ) (y : X → K) :
    read a h (blocks ts) (j y) = j (product p z c ts y) := by
  induction ts generalizing y with
  | nil => rfl
  | cons t ts ih =>
    rw [blocks,read_append,read_replicate]
    change read a h (blocks ts) (h ((a^[t]) (j y)))=_
    rw [between,ih]
    rfl

variable [Zero V]

theorem carrier_iff (a : V ≃ V) (h : V → V) (j : (X → K) → V) (l : V → (X → K))
    (az : a 0=0) (jz : j 0=0) (ji : Function.Injective j) (ls : Function.Surjective l)
    (firstH : ∀ x, h x=j (l x))
    (p : X ≃ X) (z : X) (c : ℕ → K)
    (between : ∀ t y, h ((a^[t]) (j y)) = j (weighted p z (c t) y))
    (f b : ℕ) (ts : List ℕ) :
    (∀ x, read a h (spelling f ts b) x=0) ↔ product p z c ts=0 := by
  have iter_zero (n : ℕ) : (a^[n]) 0=0 := Function.iterate_fixed az n
  have form (x : V) : read a h (spelling f ts b) x =
      (a^[b]) (j (product p z c ts (l ((a^[f]) x)))) := by
    unfold spelling
    rw [read_append,read_replicate,read_append,read_replicate]
    change (a^[b]) (read a h (blocks ts) (h ((a^[f]) x)))=_
    rw [firstH,compressed_read _ _ _ _ _ _ between]
  constructor
  · intro hz
    apply LinearMap.ext
    intro u
    obtain ⟨v,hv⟩ := ls u
    obtain ⟨x,hx⟩ := (a.surjective.iterate f) v
    have hzero := hz x
    rw [form,hx,hv,←iter_zero b] at hzero
    have hinner := (a.injective.iterate b) hzero
    rw [← jz] at hinner
    exact ji hinner
  · intro hzero x
    rw [form,hzero,LinearMap.zero_apply,jz,iter_zero]

/-- Exact minimum among all original two-letter words, once the two
physical carrier identities are verified. The one-H output map l includes
the initial cyclic shift, so its surjectivity is the only needed endpoint
condition. -/
theorem exact_clock [Nontrivial V] [DecidableEq K] (r p q : ℕ)
    (cp : p.Coprime q) (hpq : 0 < p*q) (ζ : K) (hz : ζ ≠ 0) (ho : ζ ≠ 1)
    (a : V ≃ V) (h : V → V) (j : (Fin (r+1) → K) → V) (l : V → (Fin (r+1) → K))
    (az : a 0=0) (jz : j 0=0) (ji : Function.Injective j) (ls : Function.Surjective l)
    (firstH : ∀ x, h x=j (l x))
    (between : ∀ t y, h ((a^[t]) (j y)) =
      j (weighted (finRotate (r+1)) 0 (clockScalar ζ p q t) y)) :
    (∀ w, (∀ x, read a h w x=0) → (r+1)*(p*q)+1 ≤ w.length) ∧
    ∃ w, (∀ x, read a h w x=0) ∧ w.length=(r+1)*(p*q)+1 := by
  let c := clockScalar ζ p q
  have cut (t : ℕ) : c t=0 ↔ p*q ∣ t+1 := clock_zero ζ hz ho p q t cp
  have bridge := carrier_iff a h j l az jz ji ls firstH (finRotate (r+1)) 0 c between
  constructor
  · intro w hw
    rcases true_word w with ⟨n,rfl⟩ | ⟨f,ts,b,rfl⟩
    · obtain ⟨v,hv⟩ := exists_ne (0 : V)
      obtain ⟨x,hx⟩ := (a.surjective.iterate n) v
      have he := hw x
      rw [read_replicate,hx] at he
      exact (hv he).elim
    · simpa using linear_lower (finRotate (r+1)) 0 (p*q) f b c cut ts ((bridge f b ts).mp hw)
  · let ts := List.replicate (r+1) (p*q-1)
    obtain ⟨kill,cost⟩ := linear_attained r (p*q) hpq c cut
    exact ⟨spelling 0 ts 0,(bridge 0 0 ts).mpr kill,cost⟩

end Carrier

#print axioms exact_clock
#print axioms carrier_iff
#print axioms clock_zero
#print axioms clock_values
#print axioms linear_lower
#print axioms linear_attained
#print axioms true_word
#print axioms actual_cost
#print axioms attained
end Cerny77.ClockCost
