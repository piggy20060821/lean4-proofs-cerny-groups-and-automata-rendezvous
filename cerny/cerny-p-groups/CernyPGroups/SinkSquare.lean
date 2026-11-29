import CernyPGroups.RelativeCut

/-! A real reset word to a common fixed state of length at most n choose 2. -/
namespace Cerny63.SinkSquare
open LivePairs53 (run)
open Cerny57.RelativeCut (run_append)
variable {Q A : Type} [Fintype Q] (δ : A → Q → Q) (z : Q)

omit [Fintype Q] in
private theorem sink_stays (fixed : ∀ a,δ a z=z) (u : List A) : run δ u z=z := by
  induction u with
  | nil => rfl
  | cons a u ih => change run δ u (δ a z)=z; rwa [fixed]

/-- From a k-set of possible starting points one of them reaches a common
accessible target in at most n-k real keys. No invariance of the target is needed. -/
theorem first_arrival (accessible : ∀x,∃ w,run δ w x=z) (T : Finset Q) (someT : T.Nonempty) :
    ∃ u : List A,u.length ≤ Fintype.card Q-T.card ∧ ∃x∈T,run δ u x=z := by
  classical
  let ball (k : ℕ) := Finset.univ.filter (fun x ↦ ∃w : List A,w.length ≤ k ∧ run δ w x=z)
  have mem (k : ℕ) (x : Q) : x∈ball k ↔ ∃w : List A,w.length ≤ k ∧ run δ w x=z := by simp [ball]
  have mono {i j : ℕ} (le : i≤j) : ball i⊆ball j := by
    intro x hx
    obtain ⟨w,hw,e⟩ := (mem i x).mp hx
    exact (mem j x).mpr ⟨w,hw.trans le,e⟩
  have contains (k : ℕ) : z∈ball k := (mem k z).mpr ⟨[],by simp,rfl⟩
  have growth (k : ℕ) (proper : ball k ≠ Finset.univ) : (ball k).card < (ball (k+1)).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨mono (by omega),?_⟩
    intro eq
    apply proper
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨w,e⟩ := accessible x
    induction w generalizing x with
    | nil => change x=z at e; exact e ▸ contains k
    | cons a w ih =>
      have prev := ih (δ a x) e
      obtain ⟨u,le,eu⟩ := (mem k _).mp prev
      rw [eq]
      exact (mem _ _).mpr ⟨a::u,by simpa using le,eu⟩
  let b := Fintype.card Q-T.card
  by_contra! no
  have dis : Disjoint T (ball b) := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    obtain ⟨w,hw,e⟩ := (mem _ _).mp hb
    exact no w hw x hx e
  have small : (ball b).card + T.card ≤ Fintype.card Q := by
    have h := Finset.card_le_univ (ball b ∪ T)
    rwa [Finset.card_union_of_disjoint dis.symm] at h
  have never {k : ℕ} (bound : k≤b) : ball k ≠ Finset.univ := by
    intro full
    obtain ⟨x,hx⟩ := someT
    exact Finset.disjoint_left.mp dis hx (mono bound (full ▸ Finset.mem_univ x))
  have too_big (k : ℕ) (bound : k≤b) : k+1≤(ball k).card := by
    induction k with
    | zero => exact Finset.card_pos.mpr ⟨z,contains _⟩
    | succ k ih =>
      have old := ih (by omega)
      have advance := growth k (never (by omega))
      omega
  have large := too_big b le_rfl
  dsimp [b] at small large
  have cardT := Finset.card_le_univ T
  omega

private theorem evacuate [DecidableEq Q] (fixed : ∀ a,δ a z=z)
    (accessible : ∀x,∃ w,run δ w x=z) (T : Finset Q) :
    ∃ w : List A,(∀x∈T,run δ w x=z) ∧
      w.length + (Fintype.card Q-T.card).choose 2 ≤ (Fintype.card Q).choose 2 := by
  classical
  by_cases empty : T=∅
  · subst T
    exact ⟨[],by simp,by simp⟩
  · obtain ⟨u,hu,x,hx,lands⟩ := first_arrival δ z accessible T (Finset.nonempty_iff_ne_empty.mpr empty)
    let N := ((T.erase x).image (run δ u)).erase z
    have nc : N.card<T.card := by
      have le := Finset.card_le_card (Finset.erase_subset z ((T.erase x).image (run δ u)))
      have le2 := Finset.card_image_le (s:=T.erase x) (f:=run δ u)
      have less := Finset.card_erase_lt_of_mem hx
      change (((T.erase x).image (run δ u)).erase z).card<T.card
      omega
    obtain ⟨w,donew,price⟩ := evacuate fixed accessible N
    refine ⟨u++w,?_,?_⟩
    · intro y hy
      rw [run_append]
      by_cases inZ : run δ u y=z
      · rw [inZ,sink_stays δ z fixed]
      · apply donew
        apply Finset.mem_erase.mpr
        refine ⟨inZ,Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨?_,hy⟩,rfl⟩⟩
        exact fun eq ↦ inZ (eq ▸ lands)
    · have subset := Finset.card_le_univ T
      have more := Nat.choose_le_choose 2
        (show (Fintype.card Q-T.card)+1 ≤ Fintype.card Q-N.card by omega)
      rw [Nat.choose_succ_succ' _ 1,Nat.choose_one_right] at more
      norm_num only at more
      simp only [List.length_append]
      omega
termination_by T.card

theorem sink_triangle (fixed : ∀ a,δ a z=z)
    (sync : ∃ w : List A,∃ q,∀x,run δ w x=q) :
    ∃ w : List A,(∀x,run δ w x=z) ∧ w.length ≤ (Fintype.card Q).choose 2 := by
  classical
  obtain ⟨v,q,reset⟩ := sync
  have qz := (reset z).symm.trans (sink_stays δ z fixed v)
  obtain ⟨w,donew,price⟩ := evacuate δ z fixed (fun x ↦ ⟨v,(reset x).trans qz⟩) Finset.univ
  exact ⟨w,fun x ↦ donew _ (Finset.mem_univ x),by simpa using price⟩

theorem sink_square (large : 2 ≤ Fintype.card Q) (fixed : ∀ a,δ a z=z)
    (sync : ∃ w : List A,∃ q,∀x,run δ w x=q) :
    ∃ w : List A,(∀x,run δ w x=z) ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  obtain ⟨w,ok,le⟩ := sink_triangle δ z fixed sync
  refine ⟨w,ok,le.trans ?_⟩
  rw [Nat.choose_two_right]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le large
  rw [hk]
  have sub : 2+k-1=k+1 := by omega
  rw [sub]
  have num : (2+k)*(k+1) ≤ 2*((k+1)^2) := by nlinarith
  omega

#print axioms first_arrival
#print axioms sink_triangle
#print axioms sink_square
end Cerny63.SinkSquare
