import CernyOpenProblems.Round77.ClockCost

namespace Cerny77.ConcreteClock

open scoped BigOperators
open Cerny77.ClockCost

abbrev U (K : Type*) (r : ℕ) := Fin (r+1) → K
abbrev V (K : Type*) (p q r : ℕ) := (ZMod p → K) × (ZMod q → K) × (Fin r → K)

variable (K : Type*) [Field K] (p q r : ℕ) [NeZero p]

def shifted (i : ZMod p) (j : ZMod q) (x : V K p q r) : V K p q r :=
  (fun k => x.1 (k-i), fun k => x.2.1 (k-j), x.2.2)

/-- Move both clocks one position forward and leave the other r coordinates fixed. -/
def A : V K p q r ≃ₗ[K] V K p q r where
  toFun := shifted K p q r 1 1
  invFun := shifted K p q r (-1) (-1)
  left_inv x := by ext <;> simp [shifted]
  right_inv x := by ext <;> simp [shifted]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def turn : U K r ≃ₗ[K] U K r where
  toFun x i := x ((finRotate (r+1)).symm i)
  invFun x i := x (finRotate (r+1) i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero p] in
theorem iterate_A (t : ℕ) (x : V K p q r) :
    ((A K p q r : V K p q r → V K p q r)^[t]) x =
      shifted K p q r (t : ZMod p) (t : ZMod q) x := by
  induction t with
  | zero => ext <;> simp [shifted]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change shifted K p q r 1 1 (shifted K p q r _ _ x) = _
    ext <;> simp [shifted,sub_sub,Nat.cast_succ,add_comm]

omit [NeZero p] in
theorem period :
    ((A K p q r : V K p q r → V K p q r)^[p*q]) = id := by
  funext x
  rw [iterate_A]
  have h₁ : ((p*q : ℕ) : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right p q)
  have h₂ : ((p*q : ℕ) : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left q p)
  ext <;> simp [shifted,h₁,h₂]

def pulse {n : ℕ} (k : ZMod n) (v : K) (i : ZMod n) : K := if i=k then v else 0

/-- Embed the first core basis vector into both clock origins. -/
def J : U K r →ₗ[K] V K p q r where
  toFun x := (pulse K (0 : ZMod p) (x 0), pulse K (0 : ZMod q) (x 0),fun i=>x i.succ)
  map_add' x y := by
    apply Prod.ext
    · funext i; by_cases hi : i=0 <;> simp [pulse,hi]
    · apply Prod.ext
      · funext i; by_cases hi : i=0 <;> simp [pulse,hi]
      · rfl
  map_smul' k x := by
    apply Prod.ext
    · funext i; by_cases hi : i=0 <;> simp [pulse,hi]
    · apply Prod.ext
      · funext i; by_cases hi : i=0 <;> simp [pulse,hi]
      · rfl

variable {K}
def readout (ζ : K) (x : V K p q r) : K :=
  (∑ i, x.1 i) + (ζ-1)*x.1 (-1) - ζ*x.2.1 (-1)

/-- The first core coordinate reads both clocks. Other coordinates are copied. -/
def L (ζ : K) : V K p q r →ₗ[K] U K r where
  toFun x := Fin.cons (readout p q r ζ x) x.2.2
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [readout,Finset.sum_add_distrib,mul_add]; ring
    · rfl
  map_smul' a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [readout,← Finset.mul_sum,smul_eq_mul]; ring
    · rfl

/-- The second actual input key. -/
def H (ζ : K) : V K p q r →ₗ[K] V K p q r :=
  (J K p q r).comp ((turn K r).toLinearMap.comp (L p q r ζ))

theorem clock_at (t n : ℕ) : (-1 : ZMod n) = (t : ZMod n) ↔ n ∣ t+1 := by
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
  constructor <;> intro h <;> linear_combination -h

omit [NeZero p] in
theorem entry (t : ℕ) (y : U K r) :
    ((A K p q r : V K p q r → V K p q r)^[t]) (J K p q r y) =
      (pulse K (t : ZMod p) (y 0),pulse K (t : ZMod q) (y 0),fun i=>y i.succ) := by
  rw [iterate_A]
  ext <;> simp [shifted,J,pulse,sub_eq_zero]

theorem observe (ζ : K) (t : ℕ) (y : U K r) :
    L p q r ζ (((A K p q r : V K p q r → V K p q r)^[t]) (J K p q r y)) =
      fun i => (if i=0 then clockScalar ζ p q t else 1)*y i := by
  rw [entry]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change readout p q r ζ _ = (if (0:Fin (r+1))=0 then _ else (1:K))*y 0
    simp only [ite_true,readout,pulse,Finset.sum_ite_eq',Finset.mem_univ,clock_at,clockScalar]
    by_cases hp : p ∣ t+1 <;> by_cases hq : q ∣ t+1 <;> simp [hp,hq] <;> ring
  · simp [L]

theorem between (ζ : K) (t : ℕ) (y : U K r) :
    H p q r ζ (((A K p q r : V K p q r → V K p q r)^[t]) (J K p q r y)) =
      J K p q r (weighted (finRotate (r+1)) 0 (clockScalar ζ p q t) y) := by
  change J K p q r (turn K r (L p q r ζ _))=_
  rw [observe]
  rfl

theorem LJ (ζ : K) (hp : 1<p) (hq : 1<q) (y : U K r) :
    L p q r ζ (J K p q r y)=y := by
  have h₁ : ¬p ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide : 0<1) h; omega
  have h₂ : ¬q ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide : 0<1) h; omega
  simpa [clockScalar,h₁,h₂] using observe p q r ζ 0 y

theorem J_injective (hp : 1<p) (hq : 1<q) : Function.Injective (J K p q r) :=
  Function.LeftInverse.injective (LJ p q r (0:K) hp hq)

theorem L_surjective (ζ : K) (hp : 1<p) (hq : 1<q) : Function.Surjective (L p q r ζ) :=
  Function.RightInverse.surjective (LJ p q r ζ hp hq)

theorem exact_threshold [DecidableEq K] (ζ : K) (hp : 1<p) (hq : 1<q)
    (cp : p.Coprime q) (hz : ζ≠0) (ho : ζ≠1) :
    (∀ w, (∀ x, read (A K p q r) (H p q r ζ) w x=0) → (r+1)*(p*q)+1≤w.length) ∧
    ∃ w, (∀ x, read (A K p q r) (H p q r ζ) w x=0) ∧ w.length=(r+1)*(p*q)+1 := by
  apply exact_clock r p q cp (Nat.mul_pos (by omega) (by omega)) ζ hz ho
    (A K p q r).toEquiv (H p q r ζ) (J K p q r)
    (fun x=>turn K r (L p q r ζ x)) (A K p q r).map_zero (J K p q r).map_zero
    (J_injective p q r hp hq)
    ((turn K r).surjective.comp (L_surjective p q r ζ hp hq)) (fun _=>rfl)
    (between p q r ζ)

theorem dimension [NeZero q] : Module.finrank K (V K p q r) = p+q+r := by
  simp [V,add_assoc]

#print axioms dimension
#print axioms between
#print axioms exact_threshold
#print axioms period
end Cerny77.ConcreteClock
