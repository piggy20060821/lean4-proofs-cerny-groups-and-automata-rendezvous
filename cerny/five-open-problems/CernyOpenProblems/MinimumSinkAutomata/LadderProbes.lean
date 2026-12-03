import Mathlib.Tactic

namespace Cerny98.LadderProbes

/-- After the probe prefix, state x≤j is at b x on the normalized chain.
A chain suffix of length l acts by truncated subtraction. -/
def sameAfter (b : ℕ → ℕ) (j l : ℕ) : Prop :=
  ∀ x ≤ j, ∀ y ≤ j, b x - l = b y - l

def first (b : ℕ → ℕ) (j k : ℕ) : Prop :=
  sameAfter b j k ∧ ∀ l < k, ¬sameAfter b j l

/-- A positive first successful suffix recovers the actual maximum of the images. -/
theorem max_probe {b : ℕ → ℕ} {j k : ℕ} (pos : 0 < k) (obs : first b j k) :
    (∀ x ≤ j, b x ≤ k) ∧ ∃ x ≤ j, b x = k := by
  have upper (x : ℕ) (hx : x ≤ j) : b x ≤ k := by
    by_contra! big
    apply obs.2 0 pos
    intro v hv w hw
    have left := obs.1 v hv x hx
    have right := obs.1 w hw x hx
    omega
  refine ⟨upper, ?_⟩
  by_contra! missing
  apply obs.2 (k-1) (by omega)
  intro x hx y hy
  have h₁ := upper x hx
  have h₂ := upper y hy
  have h₃ := missing x hx
  have h₄ := missing y hy
  omega

/-- The terminal answers of a^(h−j) b a^l determine every forced physical arrow,
including the only two possible orientations on the bottom pair. -/
theorem force {h t : ℕ} (ht : 0 < t) (size : t ≤ h) (b : ℕ → ℕ)
    (obs : ∀ j, 0 < j → j ≤ h → first b j (min j t)) :
    ((b 0 = 0 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 0)) ∧
    (∀ j, 2 ≤ j → j ≤ t → b j = j) ∧ (∀ j, t < j → j ≤ h → b j ≤ t) := by
  have bottom : first b 1 1 := by simpa [Nat.min_eq_left ht] using obs 1 (by decide) (by omega)
  obtain ⟨up, _⟩ := max_probe (by decide) bottom
  have b₀ := up 0 (by decide)
  have b₁ := up 1 le_rfl
  have ne : b 0 ≠ b 1 := by
    intro equal
    apply bottom.2 0 (by decide)
    intro x hx y hy
    interval_cases x <;> interval_cases y <;> simp [equal]
  refine ⟨by omega, ?_, ?_⟩
  · intro j lo hi
    have here : first b j j := by simpa [Nat.min_eq_left hi] using obs j (by omega) (by omega)
    have prev : first b (j-1) (j-1) := by
      simpa [Nat.min_eq_left (by omega : j-1 ≤ t)] using obs (j-1) (by omega) (by omega)
    obtain ⟨_,x,hx,val⟩ := max_probe (by omega) here
    by_cases eq : x=j
    · simpa [eq] using val
    · have := (max_probe (by omega) prev).1 x (by omega)
      omega
  · intro j lo hi
    have here : first b j t := by
      simpa [Nat.min_eq_right (Nat.le_of_lt lo)] using obs j (by omega) hi
    exact (max_probe ht here).1 j le_rfl

#print axioms max_probe
#print axioms force
end Cerny98.LadderProbes
