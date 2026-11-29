import CernyPGroups.PencilWords

namespace Cerny56.Pencil
open Polynomial
open scoped BigOperators Polynomial
variable {K I : Type} [DecidableEq K] [Fintype K] [Fintype I] [DecidableEq I]

def price (a k : K) : Nat := if k=a then 0 else 1

private theorem pad_to_window (d t m l : Nat) (hm : 0 < m) (width : d+1=t+m)
    (hd : l ≤ d) : ∃ k, t ≤ l + k*m ∧ l + k*m ≤ d := by
  let x := d-l
  refine ⟨x/m, ?_⟩
  have decomp := Nat.mod_add_div x m
  have rem := Nat.mod_lt x hm
  rw [Nat.mul_comm m] at decomp
  dsimp [x] at *
  omega

/-- A genuine short-word extension cannot fail unless every elementary
letter discrepancy on every suffix of length at most the dimension is
zero. The sign input bounds only complete actual words up to dimension+1.
The periodic observation may be used on the right; the initial observation
is invariant under a distinguished letter on the left. -/
theorem pencil_nonextension (M : K → Matrix I I ℚ) (a : K)
    (L : K → Matrix I I ℚ[X] →ₗ[ℚ[X]] ℚ[X]) (F : List K → ℚ)
    (constant : ∀ b w, L b (((w.map M).prod).map C) = C (F (b::w)-F w))
    (t m : Nat) (hm : 0 < m) (width : Fintype.card I+1=t+m)
    (shape : ∀ j ≤ Fintype.card I,
      ((letterPencil M (price a)).map (Polynomial.constantCoeff : ℚ[X] →+* ℚ)).charpoly.coeff j
      = if t ≤ j then 1 else 0)
    (left : ∀ u, F (a::u) = F u)
    (periodic : ∀ u, F (u ++ List.replicate m a) = F u)
    (failure : ∀ w, w.length ≤ Fintype.card I+1 → F w ≤ F []) :
    ∀ b u, u.length ≤ Fintype.card I → F (b::u) = F u := by
  let d := Fintype.card I
  let ν (u : List K) := (u.map (price a)).sum
  have periodK (k : Nat) (u : List K) : F (u ++ List.replicate (k*m) a) = F u := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,List.replicate_add,←List.append_assoc,periodic,ih]
  have induction_step (r : Nat) : ∀ b u, u.length ≤ d → ν u = r → F (b::u) = F u := by
    induction r using Nat.strong_induction_on with
    | h r prev =>
      have obs (u : List K) (hu : u.length ≤ d) (hr : ν u ≤ r) : F u = F [] := by
        induction u with
        | nil => rfl
        | cons x v ih =>
          have len : v.length ≤ d := by simp only [List.length_cons] at hu; omega
          by_cases xa : x = a
          · subst x
            rw [left]
            apply ih len
            simpa [ν,price] using hr
          · have step : 1+ν v ≤ r := by simpa [ν,price,xa] using hr
            have lt : ν v < r := by omega
            exact (prev (ν v) lt x v len rfl).trans (ih len (by omega))
      have sg (b : K) (u : List K) (hu : u.length ≤ d) (hr : ν u = r) :
          F (b::u) - F u ≤ 0 := by
        rw [obs u hu (le_of_eq hr),sub_nonpos]
        apply failure
        simp only [List.length_cons]
        exact Nat.add_le_add_right hu 1
      intro b u hu hr
      obtain ⟨k,low,high⟩ := pad_to_window d t m u.length hm width hu
      let p := List.replicate (k*m) a
      have plen : p.length = k*m := by simp [p]
      have deg : ((u++p).map (price a)).sum = r := by
        simpa [p,price,List.sum_append] using hr
      have z := actual_annular_each M (price a) (L b) (fun w => F (b::w) - F w)
        (constant b) r t shape
        (fun w hw hν => sub_eq_zero.mpr (prev (ν w) hν b w hw rfl))
        (sg b) (u++p) (by simpa [plen] using low) (by simpa [plen] using high) deg
      apply sub_eq_zero.mp
      change F ((b::u)++p) - F (u++p) = 0 at z
      change F ((b::u) ++ List.replicate (k*m) a) - F (u ++ List.replicate (k*m) a) = 0 at z
      rwa [periodK k (b::u),periodK k u] at z
  exact fun b u hu => induction_step (ν u) b u hu rfl

#print axioms pencil_nonextension
end Cerny56.Pencil
