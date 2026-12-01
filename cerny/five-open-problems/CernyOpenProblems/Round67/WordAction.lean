import Mathlib

/-! Word action and its image, extracted from the earlier round 58 development. -/

namespace Cerny58

variable {Q A : Type*} [DecidableEq Q]

/-- State reached when reading a word left to right. -/
def run (δ : A → Q → Q) : List A → Q → Q
  | [], q => q
  | a :: w, q => run δ w (δ a q)

/-- Image of an actual input word. -/
def imageOf (δ : A → Q → Q) (S : Finset Q) (w : List A) := S.image (run δ w)

end Cerny58
