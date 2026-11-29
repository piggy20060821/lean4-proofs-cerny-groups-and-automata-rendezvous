import CernyPGroups.AnchorCoordinates
import CernyPGroups.CycleRank

/-! The coordinate at the reference state adds a one-dimensional identity
block to the action on differences of physical state readings. -/
namespace Cerny64.Anchor
open Matrix Polynomial
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private def extendM (z : Q) : Matrix Q (J z ⊕ Unit) ℚ :=
  fun x j ↦ match j with
  | .inl i => if x = i.val then 1 else 0
  | .inr _ => 1

private def readM (z : Q) : Matrix (J z ⊕ Unit) Q ℚ :=
  fun i x ↦ match i with
  | .inl j => (if j.val = x then 1 else 0) - (if z = x then 1 else 0)
  | .inr _ => if z = x then 1 else 0

private theorem extend_read (z : Q) : extendM z * readM z = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  by_cases eq : x = z
  · subst x
    have never (j : J z) : z ≠ j.val := Ne.symm j.property
    simp [extendM, readM, never, Matrix.one_apply]
  · let i : J z := ⟨x,eq⟩
    have iff (j : J z) : x = j.val ↔ j = i :=
      ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ congrArg Subtype.val h.symm⟩
    simp [extendM, readM, iff, Matrix.one_apply, i]

private theorem table_extend (z : Q) (f : Q → Q) (x : Q) (j : J z ⊕ Unit) :
    (Cerny63.CycleRank.table ℚ f * extendM z) x j = extendM z (f x) j := by
  simp [Matrix.mul_apply, Cerny63.CycleRank.table, ite_mul]

private theorem read_difference (z : Q) (i : J z) (v : Q → ℚ) :
    (∑ x, readM z (.inl i) x * v x) = v i - v z := by
  simp only [readM, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp

private theorem read_reference (z : Q) (i : Unit) (v : Q → ℚ) :
    (∑ x, readM z (.inr i) x * v x) = v z := by
  simp [readM, ite_mul]

private def anchorRow (z : Q) (f : Q → Q) : Matrix Unit (J z) ℚ :=
  fun _ j ↦ if f z = j.val then 1 else 0

private theorem read_action (z : Q) (f : Q → Q) :
    readM z * (Cerny63.CycleRank.table ℚ f * extendM z) =
    Matrix.fromBlocks (red z f) 0 (anchorRow z f) (1 : Matrix Unit Unit ℚ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [table_extend]
  cases i with
  | inl i =>
    rw [read_difference]
    cases j with
    | inl j => rfl
    | inr j => change (1:ℚ) - 1 = 0; norm_num
  | inr i =>
    rw [read_reference]
    cases j with
    | inl j => rfl
    | inr j => cases i; cases j; rfl

private def labelEquiv (z : Q) : (J z ⊕ Unit) ≃ Q where
  toFun := Sum.elim Subtype.val (fun _ ↦ z)
  invFun x := if h : x = z then .inr () else .inl ⟨x,h⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.property]
    | inr j => simp
  right_inv x := by by_cases h : x = z <;> simp [h]

theorem table_charpoly (z : Q) (f : Q → Q) :
    (Cerny63.CycleRank.table ℚ f).charpoly = (red z f).charpoly * (X - 1) := by
  let M := Cerny63.CycleRank.table ℚ f
  have cardEq := Fintype.card_congr (labelEquiv z)
  have h := Matrix.charpoly_mul_comm_of_le (M * extendM z) (readM z) cardEq.le
  rw [Matrix.mul_assoc, extend_read, Matrix.mul_one, ← cardEq, Nat.sub_self, pow_zero, one_mul] at h
  change M.charpoly = _
  rw [h, read_action, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_one]
  simp

end Cerny64.Anchor

#print axioms Cerny64.Anchor.table_charpoly
