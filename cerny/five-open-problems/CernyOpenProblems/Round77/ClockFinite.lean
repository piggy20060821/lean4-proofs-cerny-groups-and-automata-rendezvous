import CernyOpenProblems.Round77.ConcreteClock

/-! Finiteness of the actual word transformations for a periodic clock with
sixth-root return coefficients. -/
namespace Cerny77.ClockFinite

open ClockCost

variable {K X : Type*} [Field K] [DecidableEq X]

/-- The seven possible return weights, allowing fewer roots in the base field. -/
noncomputable def weights (K : Type*) [Field K] : Finset K := by
  classical exact insert 0 (Polynomial.nthRootsFinset 6 1)

theorem mem_weights {a : K} : a ∈ weights K ↔ a = 0 ∨ a ^ 6 = 1 := by
  classical simp [weights, Polynomial.mem_nthRootsFinset (by decide : 0 < 6)]

private theorem mul_mem {a b : K} (ha : a ∈ weights K) (hb : b ∈ weights K) :
    a * b ∈ weights K := by
  rw [mem_weights] at *
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> simp [*, mul_pow]

/-- Each output row reads a single input coordinate and its weight may be zero.
The input-coordinate assignments form a permutation, ensuring column sparsity too. -/
abbrev Code (X K : Type*) [Field K] := (X ≃ X) × (X → ↥(weights K))

def evalCode (s : Code X K) (v : X → K) (x : X) : K := (s.2 x : K) * v (s.1 x)

theorem product_code (p : X ≃ X) (z : X) (c : ℕ → K)
    (hc : ∀ t, c t = 0 ∨ c t ^ 6 = 1) (ts : List ℕ) :
    ∃ s : Code X K, ∀ v, product p z c ts v = evalCode s v := by
  classical
  induction ts with
  | nil =>
    refine ⟨(Equiv.refl X, fun _ ↦ ⟨1, mem_weights.mpr (.inr (by simp))⟩), ?_⟩
    intro v
    funext x
    simp [product, evalCode]
  | cons t ts ih =>
    obtain ⟨⟨g, w⟩, h⟩ := ih
    let d (x : X) : K := if p.symm (g x) = z then c t else 1
    have hd (x : X) : d x ∈ weights K := by
      unfold d
      split
      · exact mem_weights.mpr (hc t)
      · exact mem_weights.mpr (.inr (by simp))
    refine ⟨(g.trans p.symm, fun x ↦ ⟨(w x : K) * d x, mul_mem (w x).2 (hd x)⟩), ?_⟩
    intro v
    change product p z c ts (weighted p z (c t) v) = _
    rw [h]
    funext x
    simp [evalCode, weighted, d, mul_assoc]

theorem finite_products [Fintype X] (p : X ≃ X) (z : X) (c : ℕ → K)
    (hc : ∀ t, c t = 0 ∨ c t ^ 6 = 1) :
    (Set.range fun ts ↦ (product p z c ts : (X → K) → (X → K))).Finite := by
  apply (Set.finite_range (evalCode (X := X) (K := K))).subset
  rintro _ ⟨ts, rfl⟩
  obtain ⟨s, hs⟩ := product_code p z c hc ts
  exact ⟨s, (funext hs).symm⟩

variable {V : Type*}

/-- A global positive period bounds the number of actual iterates independently of the carrier. -/
theorem iterate_mod (a : V → V) {m : ℕ} (period : a^[m] = id) (n : ℕ) :
    a^[n % m] = a^[n] := by
  funext x
  have h : Function.IsPeriodicPt a m x := congrFun period x
  exact h.iterate_mod_apply n

theorem finite_power (a : V → V) {m : ℕ} (hm : 0 < m) (period : a^[m] = id) :
    (Set.range fun n : ℕ ↦ a^[n]).Finite := by
  apply (Set.finite_range fun k : Fin m ↦ a^[k.val]).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨n % m, Nat.mod_lt n hm⟩, iterate_mod a period n⟩

/-- The finite bound covers every genuine two-generator word, including words
without the return letter and independent initial and final clock rotations. -/
theorem finite_read [Fintype X] (a h : V → V) (j : (X → K) → V) (l : V → (X → K))
    {m : ℕ} (hm : 0 < m) (period : a^[m] = id) (firstH : ∀ x, h x = j (l x))
    (p : X ≃ X) (z : X) (c : ℕ → K)
    (between : ∀ t y, h ((a^[t]) (j y)) = j (weighted p z (c t) y))
    (hc : ∀ t, c t = 0 ∨ c t ^ 6 = 1) :
    (Set.range (read a h)).Finite := by
  let pack (s : Fin m × Code X K × Fin m) (x : V) : V :=
    (a^[s.2.2.val]) (j (evalCode s.2.1 (l ((a^[s.1.val]) x))))
  apply ((finite_power a hm period).union (Set.finite_range pack)).subset
  rintro _ ⟨w, rfl⟩
  rcases true_word w with ⟨n, rfl⟩ | ⟨f, ts, b, rfl⟩
  · exact Or.inl ⟨n, (funext (read_replicate a h n)).symm⟩
  · obtain ⟨s, hs⟩ := product_code p z c hc ts
    refine Or.inr ⟨(⟨f % m, Nat.mod_lt f hm⟩, s, ⟨b % m, Nat.mod_lt b hm⟩), ?_⟩
    funext x
    change (a^[b % m]) (j (evalCode s (l ((a^[f % m]) x)))) = _
    rw [iterate_mod a period b, iterate_mod a period f]
    unfold spelling
    rw [read_append, read_replicate, read_append, read_replicate]
    change _ = (a^[b]) (read a h (blocks ts) (h ((a^[f]) x)))
    rw [firstH, compressed_read _ _ _ _ _ _ between, hs]

open ConcreteClock in
/-- All words on the two explicitly defined clock letters have finitely many values. -/
theorem concrete_finite (p q r : ℕ) [NeZero p] [NeZero q] (ζ : K) (he : ζ^2-ζ+1 = 0) :
    (Set.range (read (A K p q r) (H p q r ζ))).Finite := by
  apply finite_read (A K p q r) (H p q r ζ) (J K p q r)
    (fun v ↦ turn K r (L p q r ζ v)) (Nat.mul_pos (NeZero.pos p) (NeZero.pos q))
    (period K p q r) (fun _ ↦ rfl) (finRotate (r+1)) 0 (clockScalar ζ p q)
    (ConcreteClock.between p q r ζ)
  exact clock_values ζ he p q

section LinearClosure

variable {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- Chronological evaluation as an algebraic product in the linear endomorphism monoid. -/
def evalLinear (a h : Module.End F V) : List Letter → Module.End F V
  | [] => 1
  | .A :: w => evalLinear a h w * a
  | .H :: w => evalLinear a h w * h

theorem evalLinear_apply (a h : Module.End F V) (w : List Letter) (v : V) :
    evalLinear a h w v = read a h w v := by
  induction w generalizing v with
  | nil => rfl
  | cons l w ih => cases l <;> apply ih

theorem evalLinear_append (a h : Module.End F V) (u v : List Letter) :
    evalLinear a h (u ++ v) = evalLinear a h v * evalLinear a h u := by
  ext x
  simp only [Module.End.mul_apply, evalLinear_apply, read_append]

/-- Finite function semantics imply finiteness of the actual generated submonoid
in any scalar realization of the two letters. -/
theorem finite_linear_closure (a h : Module.End F V) (hs : (Set.range (read a h)).Finite) :
    ((Submonoid.closure ({a, h} : Set (Module.End F V))) : Set (Module.End F V)).Finite := by
  let words : Submonoid (Module.End F V) :=
    { carrier := Set.range (evalLinear a h)
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨v ++ u, evalLinear_append a h v u⟩ }
  have sub : Submonoid.closure ({a, h} : Set (Module.End F V)) ≤ words := by
    apply Submonoid.closure_le.mpr
    intro x hx
    rcases hx with ha | ha
    · subst x
      exact ⟨[.A], one_mul _⟩
    · change x = h at ha
      subst x
      exact ⟨[.H], one_mul _⟩
  have image : ((fun f : Module.End F V ↦ (f : V → V)) '' (words : Set _)).Finite := by
    refine hs.subset ?_
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (funext (evalLinear_apply a h w)).symm⟩
  exact (Set.Finite.of_finite_image image DFunLike.coe_injective.injOn).subset sub

end LinearClosure

#print axioms product_code
#print axioms finite_products
#print axioms finite_read
#print axioms finite_linear_closure
#print axioms concrete_finite

end Cerny77.ClockFinite
