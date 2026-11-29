import Mathlib

/-! Arbitrary-field shortening of linear observations of real words. -/
namespace OddCycle53
variable {K A V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A head letter is applied after the suffix in this (pullback) action. -/
def act (M : A → V →ₗ[K] V) (x : V) : List A → V
  | [] => x
  | a :: w => M a (act M x w)

def reach (M : A → V →ₗ[K] V) (x : V) (j : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ w : List A, w.length ≤ j ∧ act M x w = v}

theorem actual_mem (M : A → V →ₗ[K] V) (x : V) {w : List A} {j : ℕ}
    (h : w.length ≤ j) : act M x w ∈ reach M x j :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem reach_mono (M : A → V →ₗ[K] V) (x : V) (j : ℕ) :
    reach M x j ≤ reach M x (j+1) :=
  Submodule.span_mono (by rintro _ ⟨w, h, rfl⟩; exact ⟨w, by omega, rfl⟩)

theorem next_letter (M : A → V →ₗ[K] V) (x : V) (j : ℕ) (a : A) :
    reach M x j ≤ (reach M x (j+1)).comap (M a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, h, rfl⟩
  exact actual_mem M x (w := a :: w) (by simpa using h)

theorem plateau (M : A → V →ₗ[K] V) (x : V) (j : ℕ)
    (h : reach M x (j+1) = reach M x j) (w : List A) :
    act M x w ∈ reach M x j := by
  induction w with
  | nil => exact actual_mem M x (by simp)
  | cons a w ih =>
    rw [← h]
    exact next_letter M x j a ih

/-- The orbit span has stabilized by dimension minus one, for a nonzero start. -/
theorem short_span [FiniteDimensional K V] (M : A → V →ₗ[K] V) (x : V)
    (hx : x ≠ 0) (d : ℕ) (hd : Module.finrank K V ≤ d+1) (w : List A) :
    act M x w ∈ reach M x d := by
  by_contra h
  have noPlateau : ∀ j ≤ d, reach M x j < reach M x (j+1) := by
    intro j hj
    apply lt_of_le_of_ne (reach_mono M x j)
    intro heq
    have incl : reach M x j ≤ reach M x d := by
      apply Submodule.span_mono
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, by omega, rfl⟩
    exact h (incl (plateau M x j heq.symm w))
  have hn : ∀ j ≤ d+1, j+1 ≤ Module.finrank K (reach M x j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hx0 : x ∈ reach M x 0 := actual_mem M x (w := []) (by simp)
      let _inst : Nontrivial (reach M x 0) :=
        ⟨⟨⟨x, hx0⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    | succ j ih =>
      intro hj
      have hin := ih (by omega)
      have hs := Submodule.finrank_lt_finrank_of_lt (noPlateau j (by omega))
      omega
  have hu := Submodule.finrank_le (reach M x (d+1))
  have hl := hn (d+1) (by omega)
  omega

/-- Any nonzero linear observation is witnessed by an actual short word. -/
theorem short_witness [FiniteDimensional K V] (M : A → V →ₗ[K] V) (x : V)
    (hx : x ≠ 0) (d : ℕ) (hd : Module.finrank K V ≤ d+1)
    (f : V →ₗ[K] K) (w : List A) (hw : f (act M x w) ≠ 0) :
    ∃ u : List A, u.length ≤ d ∧ f (act M x u) ≠ 0 := by
  by_contra fail
  push Not at fail
  have h : reach M x d ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact fail u hu
  exact hw (h (short_span M x hx d hd w))
end OddCycle53
namespace OddCycle53
abbrev K₂ := ZMod 2
abbrev Q (m : ℕ) := Option (Fin m)
abbrev Tri (m : ℕ) := (j : Fin m) × Fin j.val
abbrev Vec (m : ℕ) := K₂ × (Tri m → K₂)
variable {m : ℕ}
def lo (t : Tri m) : Q m := some ⟨t.2.val, lt_trans t.2.isLt t.1.isLt⟩
def hi (t : Tri m) : Q m := some t.1

def edge (x y : Q m) : (Tri m → K₂) →ₗ[K₂] K₂ :=
  match x, y with
  | some i, some j =>
    if h : i < j then LinearMap.proj ⟨j, ⟨i.val,h⟩⟩
    else if h : j < i then LinearMap.proj ⟨i, ⟨j.val,h⟩⟩ else 0
  | _, _ => 0

def survive (f : Q m → Q m) (x y : Q m) : K₂ := if f x = f y then 0 else 1
theorem surv_comm (f : Q m → Q m) (x y : Q m) :
    survive f x y = survive f y x := by simp [survive, eq_comm]
@[simp] theorem surv_self (f : Q m → Q m) (x : Q m) : survive f x x = 0 := by simp [survive]

def signa (f : Q m → Q m) : Tri m → K₂ :=
  fun t => survive f (lo t) (hi t) + survive f none (lo t) + survive f none (hi t)

theorem double (k : K₂) : k + k = 0 := by
  have hz : (2 : K₂) = 0 := by decide
  rw [← two_mul, hz, zero_mul]

theorem edge_sig (f : Q m → Q m) (x y : Q m) :
    edge x y (signa f) = survive f x y + survive f none x + survive f none y := by
  cases x with
  | none =>
    simp [edge, double]
  | some i =>
    cases y with
    | none => simp [edge, surv_comm f (some i) none, double]
    | some j =>
      rcases lt_trichotomy i j with hij|hij|hji
      · simp [edge, hij, signa, lo, hi]
      · subst j
        simp [edge, double]
      · simp [edge, hji, not_lt_of_gt hji, signa, lo, hi,
          surv_comm f (some j) (some i), add_right_comm]

def pull (a : Q m → Q m) : Vec m →ₗ[K₂] Vec m :=
  LinearMap.prodMap LinearMap.id (LinearMap.pi fun t : Tri m =>
    edge (a (lo t)) (a (hi t)) + edge (a none) (a (lo t)) + edge (a none) (a (hi t)))

theorem pull_sig (a f : Q m → Q m) :
    pull a (1,signa f) = (1,signa (f ∘ a)) := by
  apply Prod.ext
  · rfl
  · funext t
    change edge _ _ (signa f) + edge _ _ (signa f) + edge _ _ (signa f) = _
    rw [edge_sig,edge_sig,edge_sig]
    change _ = survive f (a (lo t)) (a (hi t)) + survive f (a none) (a (lo t)) +
      survive f (a none) (a (hi t))
    have hchar : (2 : K₂) = 0 := by decide
    ring_nf
    all_goals simp [hchar]

def word {A : Type*} (a : A → Q m → Q m) : List A → Q m → Q m
  | [] => id
  | c :: w => word a w ∘ a c

theorem word_vector {A : Type*} (a : A → Q m → Q m) (w : List A) :
    act (fun c => pull (a c)) (1,signa id) w = (1,signa (word a w)) := by
  induction w with
  | nil => rfl
  | cons c w ih => simpa [act, word, ih] using pull_sig (a c) (word a w)

theorem dimension (m : ℕ) : Module.finrank K₂ (Vec m) = m.choose 2 + 1 := by
  simp [Vec, Tri, Module.finrank_prod, Fintype.card_sigma, Nat.choose_two_right, add_comm]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) m).trans (Finset.sum_range_id m)

def compatible (H : Q m → Q m → Prop) : Submodule K₂ (Vec m) where
  carrier := {v | ∃ p : Q m → K₂, ∀ x y, H x y → edge x y v.2 = v.1 + p x + p y}
  zero_mem' := by exact ⟨0, by simp⟩
  add_mem' := by
    rintro v u ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q, ?_⟩
    intro x y h
    change edge x y (v.2 + u.2) = (v.1 + u.1) + (p x + q x) + (p y + q y)
    rw [map_add,hp x y h,hq x y h]
    abel
  smul_mem' := by
    rintro r v ⟨p,hp⟩
    refine ⟨r • p, ?_⟩
    intro x y h
    change edge x y (r • v.2) = r * v.1 + r * p x + r * p y
    rw [map_smul,hp x y h]
    simp [mul_add]

theorem rank_two_zero (f : Q m → Q m) (s t : Q m) (hrank : ∀ x, f x = s ∨ f x = t) :
    signa f = 0 := by
  funext ij
  rcases hrank none with ho | ho <;> rcases hrank (lo ij) with hl | hl <;>
    rcases hrank (hi ij) with hh | hh <;>
    by_cases hst : s = t <;> simp [signa,survive,ho,hl,hh,hst,Ne.symm,eq_comm] <;> decide

/-- Existence of a literal rank-at-most-two word implies a two-colouring of
all pairs that remain unmerged by EVERY literal word of length ≤ choose(m,2).
State count is m+1. No constant word is required. -/
theorem hard_pairs_bipartite {A : Type*} (a : A → Q m → Q m)
    (last : List A) (s t : Q m) (hrank : ∀ x, word a last x = s ∨ word a last x = t) :
    ∃ p : Q m → K₂, ∀ x y, (∀ w : List A, w.length ≤ m.choose 2 → word a w x ≠ word a w y) →
      p x ≠ p y := by
  let H := fun x y : Q m => ∀ w : List A, w.length ≤ m.choose 2 → word a w x ≠ word a w y
  have incl : reach (fun c => pull (a c)) (1,signa id) (m.choose 2) ≤ compatible H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    rw [word_vector]
    refine ⟨fun x => survive (word a w) none x, ?_⟩
    intro x y hxy
    rw [edge_sig]
    simp [survive, hxy w hw]
  have hx : (1,signa (id : Q m → Q m)) ≠ (0 : Vec m) := by
    intro h
    have hh := congrArg Prod.fst h
    exact one_ne_zero hh
  have hlast := incl (short_span (fun c => pull (a c)) _ hx (m.choose 2) (by rw [dimension]) last)
  rw [word_vector] at hlast
  have hz := rank_two_zero (word a last) s t hrank
  rw [hz] at hlast
  obtain ⟨p,hp⟩ := hlast
  refine ⟨p, ?_⟩
  intro x y hxy heq
  have h := hp x y hxy
  change edge x y 0 = 1 + p x + p y at h
  rw [map_zero, heq, add_assoc, double, add_zero] at h
  exact zero_ne_one h
end OddCycle53
namespace OddCycle53
variable {m : ℕ} {I : Type*} [Fintype I]

/-- The even-degree condition on a family of edges, allowing multiplicities. -/
def EvenDegrees (x y : I → Q m) : Prop :=
  ∀ q, (∑ i, ((if x i = q then 1 else 0) + (if y i = q then 1 else 0) : K₂)) = 0

theorem cut_even (x y : I → Q m) (h : EvenDegrees x y) (p : Q m → K₂) :
    ∑ i, (p (x i) + p (y i)) = 0 := by
  classical
  calc
    _ = ∑ i, ∑ q : Q m, p q * ((if x i = q then 1 else 0) + (if y i = q then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    _ = ∑ q : Q m, p q * ∑ i, ((if x i = q then 1 else 0) + (if y i = q then 1 else 0)) := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro q _
      rw [h q, mul_zero]

noncomputable def observe (x y : I → Q m) : Vec m →ₗ[K₂] K₂ :=
  (LinearMap.fst K₂ K₂ (Tri m → K₂)) +
  ∑ i, (edge (x i) (y i)).comp (LinearMap.snd K₂ K₂ (Tri m → K₂))

theorem observation (x y : I → Q m) (h : EvenDegrees x y) (f : Q m → Q m) :
    observe x y (1, signa f) = 1 + ∑ i, survive f (x i) (y i) := by
  have he := cut_even x y h (survive f none)
  simp only [Finset.sum_add_distrib] at he
  simp [observe, LinearMap.sum_apply, edge_sig, Finset.sum_add_distrib]
  linear_combination he

/-- For an odd Eulerian family of edges, a real word of length ≤ choose(m,2)
merges an odd number of *its own selected edges*. No circular ordering is used. -/
theorem odd_eulerian_merge {A : Type*} (a : A → Q m → Q m)
    (last : List A) (s t : Q m) (hrank : ∀ q, word a last q = s ∨ word a last q = t)
    (x y : I → Q m) (heven : EvenDegrees x y) (hodd : (Fintype.card I : K₂) = 1) :
    ∃ u : List A, u.length ≤ m.choose 2 ∧
      (∑ i, (if word a u (x i) = word a u (y i) then 1 else 0 : K₂)) = 1 := by
  have hlast : observe x y (act (fun c => pull (a c)) (1,signa id) last) ≠ 0 := by
    rw [word_vector, rank_two_zero (word a last) s t hrank]
    simp [observe, LinearMap.sum_apply]
  have hstart : (1,signa (id : Q m → Q m)) ≠ (0 : Vec m) := by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)
  obtain ⟨u,hu,hobs⟩ := short_witness (fun c => pull (a c)) _ hstart (m.choose 2)
    (by rw [dimension]) (observe x y) last hlast
  rw [word_vector, observation x y heven] at hobs
  refine ⟨u,hu,?_⟩
  have heq : ∀ i, (if word a u (x i) = word a u (y i) then 1 else 0 : K₂) =
      1 + survive (word a u) (x i) (y i) := by
    intro i
    by_cases e : word a u (x i) = word a u (y i)
    · simp [e,survive]
    · simp only [e, ite_false, survive]
      decide
  simp only [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hodd]
  exact (show ∀ z : K₂, z ≠ 0 → z = 1 by decide) _ hobs
end OddCycle53
namespace OddCycle53
variable {m : ℕ}

/-- For EVERY real long suffix, the edges it merges among the still-hard pairs
constitute a cut. The automaton needs no low-rank word or synchronizability. -/
theorem every_word_cuts_hard_pairs {A : Type*} (a : A → Q m → Q m) (last : List A) :
    ∃ p : Q m → K₂, ∀ x y, (∀ w : List A, w.length ≤ m.choose 2 → word a w x ≠ word a w y) →
      survive (word a last) x y = 1 + p x + p y := by
  let H := fun x y : Q m => ∀ w : List A, w.length ≤ m.choose 2 → word a w x ≠ word a w y
  have incl : reach (fun c => pull (a c)) (1,signa id) (m.choose 2) ≤ compatible H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    rw [word_vector]
    refine ⟨fun x => survive (word a w) none x, ?_⟩
    intro x y hxy
    rw [edge_sig]
    simp [survive,hxy w hw]
  have hx : (1,signa (id : Q m → Q m)) ≠ (0 : Vec m) := by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)
  have hlast := incl (short_span (fun c => pull (a c)) _ hx (m.choose 2) (by rw [dimension]) last)
  rw [word_vector] at hlast
  obtain ⟨p,hp⟩ := hlast
  let f := word a last
  refine ⟨fun x => p x + survive f none x,?_⟩
  intro x y hxy
  have hh := hp x y hxy
  change edge x y (signa f) = 1 + p x + p y at hh
  rw [edge_sig] at hh
  change survive f x y = _
  calc
    _ = survive f x y + ((survive f none x + survive f none x) +
        (survive f none y + survive f none y)) := by simp [double]
    _ = (survive f x y + survive f none x + survive f none y) +
        survive f none x + survive f none y := by abel
    _ = 1 + (p x + survive f none x) + (p y + survive f none y) := by rw [hh]; abel
end OddCycle53

#print axioms OddCycle53.short_span
#print axioms OddCycle53.short_witness
#print axioms OddCycle53.hard_pairs_bipartite
#print axioms OddCycle53.odd_eulerian_merge
#print axioms OddCycle53.every_word_cuts_hard_pairs
