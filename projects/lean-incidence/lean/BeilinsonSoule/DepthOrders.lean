module

public import BeilinsonSoule.DepthLine

/-!
Prescribed orders at all the sites at once. The inputs separate
the approximation on a common rational line from the order choice
for the auxiliary parameter in the two-symbol calculation.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Depth

variable {F I W : Type*} [Field F] [AddCommGroup W]

structure Places (F I : Type*) [Field F] where
  ord : I → F → ℤ
  one : ∀ i, ord i 1 = 0
  mul : ∀ i a b, a ≠ 0 → b ≠ 0 → ord i (a*b) = ord i a + ord i b
  sub : ∀ i a b, a ≠ 0 → b ≠ 0 → a-b ≠ 0 → min (ord i a) (ord i b) ≤ ord i (a-b)
  strict : ∀ i a, a ≠ 0 → 0 < ord i (a-1) → ord i a = 0

namespace Places

variable (P : Places F I)

def deep (i : I) (m : ℤ) (w : F) := w = 0 ∨ m ≤ P.ord i w

theorem neg (i : I) {w : F} (h : w ≠ 0) : P.ord i (-w) = P.ord i w := by
  have g : P.ord i (-1) = 0 := by
    have e := P.mul i (-1) (-1) (by simp) (by simp)
    rw [neg_mul_neg,one_mul,P.one] at e
    omega
  rw [← neg_one_mul w,P.mul i _ _ (by simp) h,g,zero_add]

theorem diff (i : I) (m : ℤ) {x y : F} (hx : P.deep i m x) (hy : P.deep i m y) :
    P.deep i m (x-y) := by
  by_cases e : x-y = 0
  · exact Or.inl e
  by_cases x0 : x = 0
  · rw [x0,zero_sub] at e ⊢
    exact Or.inr (by rw [P.neg i (neg_ne_zero.mp e)];exact hy.resolve_left (neg_ne_zero.mp e))
  by_cases y0 : y = 0
  · rw [y0,sub_zero]
    exact hx
  exact Or.inr (le_trans (le_min (hx.resolve_left x0) (hy.resolve_left y0))
    (P.sub _ _ _ x0 y0 e))

theorem div (i : I) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.ord i (a/b) = P.ord i a - P.ord i b := by
  apply eq_sub_iff_add_eq.mpr
  rw [← P.mul i _ _ (div_ne_zero ha hb) hb,div_mul_cancel₀ _ hb]

def close (b : I → ℤ) (x : F) := x ≠ 0 ∧ ∀ i, P.deep i (b i) (x-1)

variable (b : I → ℤ) (pos : ∀ i, 0 < b i)

include pos in
theorem unit {x : F} (hx : P.close b x) (i : I) : P.ord i x = 0 := by
  rcases hx.2 i with h|h
  · rw [sub_eq_zero.mp h,P.one]
  exact P.strict _ _ hx.1 (lt_of_lt_of_le (pos i) h)

def group (pos : ∀ i, 0 < b i) : Group F where
  ok := P.close b
  nz _ hx := hx.1
  one := ⟨one_ne_zero,fun _ => Or.inl (sub_self _)⟩
  div x y hx hy := by
    refine ⟨div_ne_zero hx.1 hy.1,fun i => ?_⟩
    rw [div_sub_one hy.1]
    have h := P.diff i _ (hx.2 i) (hy.2 i)
    rw [sub_sub_sub_cancel_right] at h
    by_cases q : x-y = 0
    · exact Or.inl (by rw [q,zero_div])
    exact Or.inr (by rw [P.div i q hy.1,P.unit b pos hy i,sub_zero]; exact h.resolve_left q)

variable [Nonempty I]

include pos in
theorem perturbed {w : F} (h : ∀ i, P.deep i (b i) w) : P.close b (1+w) := by
  refine ⟨?_,fun i => by rw [add_sub_cancel_left]; exact h i⟩
  intro z
  obtain ⟨i⟩ := ‹Nonempty I›
  have e : w = -1 := by rw [add_comm,add_eq_zero_iff_eq_neg] at z;exact z
  have r := h i
  rw [e] at r
  have a := r.resolve_left (by simp)
  rw [P.neg i one_ne_zero,P.one] at a
  exact (pos i).not_ge a

include pos in
theorem adm {w g : F} (hg : g ≠ 0) (lo : ∀ i, b i ≤ P.ord i g)
    (hi : ∀ i, P.deep i (b i + P.ord i g) w) :
    Pairing.admissible (P.group b pos) w g := by
  refine ⟨hg,?_,?_⟩
  · rw [sub_eq_add_neg]
    apply P.perturbed b pos
    intro i
    exact Or.inr (by rw [P.neg i hg];exact lo i)
  · apply P.perturbed b pos
    intro i
    by_cases h : w = 0
    · exact Or.inl (by rw [h,zero_div])
    exact Or.inr (by rw [P.div i h hg];exact le_sub_iff_add_le.mpr ((hi i).resolve_left h))

def Choice := ∀ n : I → ℤ, ∃ g : F, g ≠ 0 ∧ ∀ i, P.ord i g = n i

include pos in
theorem ready (choice : P.Choice) {w f : F} (hf : f ≠ 0)
    (small : ∀ i, P.deep i (2*b i + |P.ord i f|) w) :
    Pairing.suitable (P.group b pos) w f := by
  obtain ⟨g,hg,eg⟩ := choice fun i => b i + max 0 (-P.ord i f)
  have both (i : I) := P.mul i f g hf hg
  refine ⟨P.perturbed b pos ?_,g,P.adm b pos hg ?_ ?_,
    P.adm b pos (mul_ne_zero hf hg) ?_ ?_⟩
  all_goals
    intro i
    have e := eg i
    have d := both i
    have p := pos i
    have m := small i
    unfold deep at m
    rw [abs_eq_max_neg] at m
    first
    | omega
    | unfold deep
      rcases m with z|v
      · exact Or.inl z
      · exact Or.inr (by omega)

variable {K : Subfield F} {t : F}

def Approx (P : Places F I) (K : Subfield F) (t : F) :=
  ∀ x : F, x ≠ 0 → ∀ n : I → ℤ, ∃ u, Line K t u ∧ ∀ i, P.deep i (n i) (x/u - 1)

include pos in
theorem four [Module ℚ W] (B : Pairing F W)
    (constant : ∀ a ∈ K, ∀ c : F, a ≠ 0 → c ≠ 0 → B.ev a c = 0)
    (choice : P.Choice) (approx : P.Approx K t)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    B.Four (P.group b pos) (B.ev x y) := by
  obtain ⟨u,hu,eu⟩ := approx x hx (fun i => 2*b i + |P.ord i y|)
  obtain ⟨v,hv,ev⟩ := approx y hy (fun i => 2*b i + |P.ord i u|)
  exact B.four constant _ hx hy hu hv (P.ready b pos choice hy eu)
    (P.ready b pos choice hu.nz ev)

end Places
end BeilinsonSoule.Depth
