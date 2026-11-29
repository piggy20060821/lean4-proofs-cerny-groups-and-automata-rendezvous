import Std

namespace LivePairs53

variable {Q Key : Type} (act : Key → Q → Q)

def run : List Key → Q → Q
  | [], x => x
  | a :: w, x => run w (act a x)

def legal (keys w : List Key) := ∀ a ∈ w, a ∈ keys

def conflict (a b : Key) (x y : Q) :=
  act a x ≠ act b x ∧ act a y ≠ act b y ∧ act a x ≠ act a y ∧ act b x ≠ act b y

/-- Conflicts are excluded only for pairs actually coexisting after a common word. -/
def safe (keys : List Key) (S : Q → Prop) :=
  ∀ w, legal keys w → ∀ x, S x → ∀ y, S y → ∀ a ∈ keys, ∀ b ∈ keys,
    ¬conflict act a b (run act w x) (run act w y)

def forward (a : Key) (S : Q → Prop) (y : Q) := ∃ x, S x ∧ act a x = y

def possible (keys : List Key) (Z : Q → Prop) : Nat → Q → Prop
  | 0, x => Z x
  | h+1, x => ∃ a ∈ keys, possible keys Z h (act a x)

private theorem safe_step {keys : List Key} {S : Q → Prop} {a : Key} (ha : a ∈ keys)
    (h : safe act keys S) : safe act keys (forward act a S) := by
  intro w hw x hx0 y hy0 f hf g hg
  obtain ⟨x0,hx,he⟩ := hx0
  obtain ⟨y0,hy,he2⟩ := hy0
  subst x
  subst y
  apply h (a::w) _ x0 hx y0 hy f hf g hg
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hw'
  · exact ha
  · exact hw _ hw'

private theorem comparable {keys : List Key} {S : Q → Prop} (h : safe act keys S)
    {a b : Key} (ha : a ∈ keys) (hb : b ∈ keys) (Z : Q → Prop) :
    (∀ x, S x → Z (act a x) → Z (act b x)) ∨
    (∀ x, S x → Z (act b x) → Z (act a x)) := by
  classical
  by_cases hab : ∀ x, S x → Z (act a x) → Z (act b x)
  · exact Or.inl hab
  · obtain ⟨x,hx⟩ := Classical.not_forall.mp hab
    obtain ⟨hsx,hx⟩ := Classical.not_imp.mp hx
    obtain ⟨hax,hbx⟩ := Classical.not_imp.mp hx
    right
    intro y hsy hby
    by_cases hay : Z (act a y)
    · exact hay
    · exfalso
      apply h [] (by simp [legal]) x hsx y hsy a ha b hb
      exact ⟨fun he => hbx (he ▸ hax), fun he => hay (he.symm ▸ hby),
             fun he => hay (he ▸ hax), fun he => hbx (he.symm ▸ hby)⟩

private theorem maximum {keys : List Key} {S : Q → Prop} (h : safe act keys S)
    (Z : Q → Prop) (candidates : List Key) (nonempty : candidates ≠ [])
    (sub : ∀ a ∈ candidates, a ∈ keys) :
    ∃ a ∈ candidates, ∀ x, S x → (∃ b ∈ candidates, Z (act b x)) → Z (act a x) := by
  induction candidates with
  | nil => contradiction
  | cons a tail ih =>
    by_cases empty : tail = []
    · subst tail
      refine ⟨a, by simp, ?_⟩
      intro x _ ⟨b,hb,hy⟩
      simpa only [List.mem_singleton.mp hb] using hy
    · obtain ⟨b,hb,hw⟩ := ih empty (fun k hk => sub k (List.mem_cons_of_mem _ hk))
      rcases comparable act h (sub a (by simp)) (sub b (List.mem_cons_of_mem _ hb)) Z with h1 | h2
      · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
        intro x hx ⟨k,hk,hz⟩
        rcases List.mem_cons.mp hk with rfl | ht
        · exact h1 _ hx hz
        · exact hw _ hx ⟨k,ht,hz⟩
      · refine ⟨a, by simp, ?_⟩
        intro x hx ⟨k,hk,hz⟩
        rcases List.mem_cons.mp hk with rfl | ht
        · exact hz
        · exact h2 _ hx (hw _ hx ⟨k,ht,hz⟩)

theorem common_word (keys : List Key) (nonempty : keys ≠ []) (S Z : Q → Prop)
    (safeS : safe act keys S) (h : Nat) (paths : ∀ x, S x → possible act keys Z h x) :
    ∃ w, legal keys w ∧ w.length = h ∧ ∀ x, S x → Z (run act w x) := by
  induction h generalizing S with
  | zero => exact ⟨[], by simp [legal], rfl, paths⟩
  | succ h ih =>
    obtain ⟨a,ha,hmax⟩ := maximum act safeS (possible act keys Z h) keys nonempty (fun _ hk => hk)
    have next : ∀ y, forward act a S y → possible act keys Z h y := by
      intro y hy
      obtain ⟨x,hx,he⟩ := hy
      subst y
      exact hmax x hx (paths x hx)
    obtain ⟨w,hw,hlen,hz⟩ := ih _ (safe_step act ha safeS) next
    refine ⟨a::w, ?_, by simp [hlen], fun x hx => hz _ ⟨x,hx,rfl⟩⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hk
    · exact ha
    · exact hw _ hk

#print axioms common_word
end LivePairs53

