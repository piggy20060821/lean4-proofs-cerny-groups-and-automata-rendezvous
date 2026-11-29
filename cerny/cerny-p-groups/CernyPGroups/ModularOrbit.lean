import Mathlib

/-! A subset of size prime to p generates a transitive permutation module over ZMod p. -/
namespace Cerny71.ModularOrbit

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {G Q : Type*} [Group G] [MulAction G Q]
variable [Fintype Q]

private def nullRows (G : Type*) [Group G] [MulAction G Q] (p : ℕ) [Fact p.Prime]
    (S : Finset Q) : Submodule (ZMod p) (Q → ZMod p) where
  carrier := {z | ∀ g : G, ∑ x ∈ S, z (g • x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb g
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha g, hb g, add_zero]
  smul_mem' := by
    intro c a ha g
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha g, mul_zero]

private def translated (S : Finset Q) (g : G) (z : nullRows G p S) : nullRows G p S :=
  ⟨fun x ↦ z.1 (g⁻¹ • x), fun h ↦ by simpa only [mul_smul] using z.2 (g⁻¹ * h)⟩

/-- No nonzero coefficient row vanishes on every genuine group translate of S. -/
theorem detects (hG : IsPGroup p G) (trans : ∀ x y : Q, ∃ g : G, g • x = y)
    (S : Finset Q) (size : ¬p ∣ S.card) (z : Q → ZMod p) (nz : z ≠ 0) :
    ∃ g : G, (∑ x ∈ S, z (g • x)) ≠ 0 := by
  classical
  by_contra! none
  let W := nullRows G p S
  let inst : MulAction G W := {
    smul := translated S
    one_smul z := by
      apply Subtype.ext
      funext x
      change z.1 ((1 : G)⁻¹ • x) = z.1 x
      simp
    mul_smul g h z := by
      apply Subtype.ext
      funext x
      change z.1 ((g*h)⁻¹ • x) = z.1 (h⁻¹ • g⁻¹ • x)
      simp [mul_smul] }
  have zw : z ∈ W := none
  have ne : (⟨z,zw⟩ : W) ≠ 0 := fun h ↦ nz (congrArg Subtype.val h)
  have pos : 0 < Module.finrank (ZMod p) W :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,ne⟩
  have dvd : p ∣ Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p)]
    simpa using (dvd_pow_self p pos.ne')
  have fixed0 : (0 : W) ∈ MulAction.fixedPoints G W := by
    intro g
    rfl
  obtain ⟨b,fix,unequal⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point W dvd fixed0
  have same (x y : Q) : b.1 x = b.1 y := by
    obtain ⟨g,hg⟩ := trans x y
    have val := congrArg (fun r : W ↦ r.1 x) ((MulAction.mem_fixedPoints.mp fix) g⁻¹)
    change b.1 ((g⁻¹)⁻¹ • x) = b.1 x at val
    simpa [hg] using val.symm
  have nonempty : S.Nonempty := by
    by_contra! hempty
    apply size
    simp [hempty]
  obtain ⟨q,_⟩ := nonempty
  have vanish := b.2 (1 : G)
  have product : (S.card : ZMod p) * b.1 q = 0 := by
    simpa [one_smul, fun x ↦ same x q] using vanish
  have bq : b.1 q = 0 :=
    (mul_eq_zero.mp product).resolve_left (fun h ↦ size ((ZMod.natCast_eq_zero_iff _ _).mp h))
  apply unequal
  apply Subtype.ext
  funext x
  change 0 = b.1 x
  exact ((same x q).trans bq).symm

/-- The delta-vector sum is the indicator of the ordinary image gS. -/
def indicator [DecidableEq Q] (p : ℕ) (g : G) (S : Finset Q) : Q → ZMod p :=
  ∑ x ∈ S, Pi.single (g • x) (1 : ZMod p)

/-- The indicator translates span the entire permutation module. -/
theorem spans [DecidableEq Q] (hG : IsPGroup p G) (trans : ∀ x y : Q, ∃ g : G, g • x = y)
    (S : Finset Q) (size : ¬p ∣ S.card) :
    Submodule.span (ZMod p) (Set.range (fun g : G ↦ indicator p g S)) = ⊤ := by
  classical
  let W := Submodule.span (ZMod p) (Set.range (fun g : G ↦ indicator p g S))
  change W = ⊤
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  let coeff (x : Q) := f (Pi.single x (1 : ZMod p))
  have zero : coeff = 0 := by
    by_contra nz
    obtain ⟨g,neq⟩ := detects hG trans S size coeff nz
    have member : indicator p g S ∈ W := Submodule.subset_span ⟨g,rfl⟩
    have kill := (W.mem_dualAnnihilator f).mp hf _ member
    exact neq (by simpa [indicator,coeff] using kill)
  apply LinearMap.ext
  intro v
  change f v = 0
  rw [← Finset.univ_sum_single v, map_sum]
  apply Finset.sum_eq_zero
  intro x _
  have eq : Pi.single x (v x) = (v x) • (Pi.single x (1 : ZMod p) : Q → ZMod p) := by
    rw [← Pi.single_smul]
    simp
  rw [eq, map_smul]
  simp [← show coeff x = f (Pi.single x (1 : ZMod p)) from rfl,zero]

end Cerny71.ModularOrbit

#print axioms Cerny71.ModularOrbit.detects
#print axioms Cerny71.ModularOrbit.spans
