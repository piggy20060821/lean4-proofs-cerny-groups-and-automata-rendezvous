import CernyOpenProblems.Round17.Automata

namespace CernyOpenProblems.Round17.QuasiSimpleFamily

def transition (m : ℕ) (a : Bool) (x : ZMod (2 * m)) : ZMod (2 * m) :=
  if a then (if x = (m : ZMod (2 * m)) + 1 then m else 0) else x + 1

variable (m : ℕ)

theorem rotation (k : ℕ) (x : ZMod (2 * m)) :
    run (transition m) (List.replicate k false) x = x + k := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih =>
    simp only [List.replicate_succ, run, ih, transition, Bool.false_eq_true, ite_false,
      Nat.cast_succ]
    abel

private theorem arbitrary_shift [NeZero (2 * m)] (x t : ZMod (2 * m)) :
    run (transition m) (List.replicate t.val false) x = x + t := by
  rw [rotation, ZMod.natCast_zmod_val]

private def Opp (x y : ZMod (2 * m)) : Prop := x = y ∨ y = x + (m : ZMod (2 * m))

theorem twice_half : (m : ZMod (2 * m)) + m = 0 := by
  rw [← Nat.cast_add]
  simp [← two_mul]

def opposite : Setoid (ZMod (2 * m)) where
  r := Opp m
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · intro x y h
      rcases h with h | rfl
      · exact Or.inl h.symm
      · right
        rw [add_assoc, twice_half, add_zero]
    · intro x y z h₁ h₂
      rcases h₁ with rfl | rfl
      · exact h₂
      rcases h₂ with rfl | rfl
      · exact Or.inr rfl
      · left
        rw [add_assoc, twice_half, add_zero]

theorem half_nonzero [NeZero (2 * m)] (hm : 2 ≤ m) :
    (m : ZMod (2 * m)) ≠ 0 := by
  have hlt : m < 2 * m := by omega
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  omega

theorem exception_ne_zero [NeZero (2 * m)] (hm : 2 ≤ m) :
    (m : ZMod (2 * m)) + 1 ≠ 0 := by
  have hlt : m + 1 < 2 * m := by omega
  intro h
  have hv : ((m + 1 : ℕ) : ZMod (2 * m)).val = 0 := by
    rw [Nat.cast_add, Nat.cast_one, h, ZMod.val_zero]
  rw [ZMod.val_natCast_of_lt hlt] at hv
  omega

theorem one_ne_zero [NeZero (2 * m)] (hm : 2 ≤ m) :
    (1 : ZMod (2 * m)) ≠ 0 := by
  have hlt : (1 : ℕ) < 2 * m := by omega
  intro h
  have hv := congrArg ZMod.val h
  rw [← Nat.cast_one (R := ZMod (2 * m))] at hv
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
  omega

theorem opposite_stable : Stable (transition m) (opposite m) := by
  intro a x y h
  cases a
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp only [transition, Bool.false_eq_true, ite_false]; abel)
  · by_cases hx : x = (m : ZMod (2 * m)) + 1 <;>
      by_cases hy : y = (m : ZMod (2 * m)) + 1 <;>
      simp [transition, hx, hy]
    · exact Or.inr (twice_half m).symm
    · exact Or.inr (by simp)

private theorem shape (w : List Bool) :
    (∃ s : ZMod (2 * m), ∀ x, run (transition m) w x = x + s) ∨
    (∃ e l h : ZMod (2 * m), ∀ x,
      run (transition m) w x = if x = e then h else l) := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl ⟨0, by simp [run]⟩
  | append_singleton w a ih =>
    rcases ih with ⟨s, hs⟩ | ⟨e, l, h, he⟩
    · cases a
      · refine Or.inl ⟨s + 1, fun x => ?_⟩
        rw [run_append, hs]
        simp [run, transition, add_assoc]
      · refine Or.inr ⟨(m : ZMod (2 * m)) + 1 - s, 0, m, fun x => ?_⟩
        rw [run_append]
        simp [run, transition, hs, eq_sub_iff_add_eq]
    · refine Or.inr ⟨e, transition m a l, transition m a h, fun x => ?_⟩
      rw [run_append, he]
      by_cases hx : x = e <;> simp [run, hx]

private theorem monolith [NeZero (2 * m)] (t : Setoid (ZMod (2 * m)))
    (stable : Stable (transition m) t) (hne : ∃ x y, x ≠ y ∧ t.r x y) :
    ∀ x y, (opposite m).r x y → t.r x y := by
  obtain ⟨a, b, hab, hr⟩ := hne
  let e : ZMod (2 * m) := (m : ZMod (2 * m)) + 1
  have forced : t.r (m : ZMod (2 * m)) 0 := by
    have shifted := stable_run stable (List.replicate (e - a).val false) hr
    rw [arbitrary_shift, arbitrary_shift] at shifted
    have ha : a + (e - a) = e := by abel
    have hb : b + (e - a) ≠ e := by
      intro eq
      apply hab
      exact add_right_cancel (ha.trans eq.symm)
    simpa [transition, e, ha, hb] using stable true _ _ shifted
  intro x y hxy
  rcases hxy with rfl | rfl
  · exact t.iseqv.refl _
  · have h := stable_run stable (List.replicate x.val false) (t.iseqv.symm forced)
    simpa [arbitrary_shift, add_comm] using h

private theorem separates [NeZero (2 * m)] (hm : 2 ≤ m) (w : List Bool)
    (flat : ∀ x y, (opposite m).r x y →
      run (transition m) w x = run (transition m) w y) : Reset (transition m) w := by
  have hn := half_nonzero m hm
  rcases shape m w with ⟨s, hs⟩ | ⟨e, l, h, he⟩
  · have z := flat 0 m (Or.inr (by simp))
    rw [hs, hs] at z
    exact False.elim (hn (add_right_cancel z.symm))
  · have other : e + (m : ZMod (2 * m)) ≠ e := by
      intro heq
      exact hn (add_left_cancel (heq.trans (add_zero e).symm))
    have eq := flat e (e + m) (Or.inr rfl)
    simp [he, other] at eq
    intro x y
    simp [he, eq]

/-- A strongly connected binary quasi-simple synchronizing automaton of every even order ≥ 4. -/
theorem examples (hm : 2 ≤ m) :
    StronglyConnected (transition m) ∧ QuasiSimple (transition m) ∧
    Reset (transition m) [true, true] := by
  let : NeZero (2 * m) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact ⟨List.replicate (y - x).val false, by rw [arbitrary_shift]; abel⟩
  · refine ⟨opposite m, opposite_stable m, ⟨0, m, ?_, Or.inr (by simp)⟩,
      ⟨0, 1, ?_⟩, monolith m, separates m hm⟩
    · exact (half_nonzero m hm).symm
    · have hlt : 1 < 2 * m := by omega
      have hmlt : m < 2 * m := by omega
      rintro (h | h)
      · exact one_ne_zero m hm h.symm
      · have hv : ((1 : ℕ) : ZMod (2 * m)).val = (m : ZMod (2 * m)).val := by
          simpa using congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hmlt] at hv
        omega
  · have h₀ := (exception_ne_zero m hm).symm
    have h₁ : (m : ZMod (2 * m)) ≠ m + 1 := by
      intro eq
      apply one_ne_zero m hm
      exact add_left_cancel (eq.symm.trans (add_zero _).symm)
    have kills (x : ZMod (2 * m)) : run (transition m) [true,true] x = 0 := by
      by_cases hx : x = (m : ZMod (2 * m)) + 1 <;> simp [run, transition, hx, h₀, h₁]
    intro x y
    rw [kills, kills]

/-- The orders of the examples are unbounded, as the state type has size 2m. -/
theorem state_count (hm : 2 ≤ m) :
    letI : NeZero (2 * m) := ⟨by omega⟩
    Fintype.card (ZMod (2 * m)) = 2 * m := by
  let : NeZero (2 * m) := ⟨by omega⟩
  exact ZMod.card (2 * m)

#print axioms examples
end CernyOpenProblems.Round17.QuasiSimpleFamily
