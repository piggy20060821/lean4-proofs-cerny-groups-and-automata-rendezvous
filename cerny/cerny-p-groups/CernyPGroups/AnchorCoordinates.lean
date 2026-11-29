import Mathlib

/-! Differences of column readings with respect to a physical base state. -/
namespace Cerny64.Anchor
variable {Q : Type*} [DecidableEq Q]

abbrev J (z : Q) := {x : Q // x ≠ z}

def anchor (z : Q) (v : Q → ℚ) : J z → ℚ := fun i ↦ v i - v z

def red (z : Q) (f : Q → Q) : Matrix (J z) (J z) ℚ := fun i j ↦
  (if f i = j.val then 1 else 0) - (if f z = j.val then 1 else 0)

end Cerny64.Anchor
