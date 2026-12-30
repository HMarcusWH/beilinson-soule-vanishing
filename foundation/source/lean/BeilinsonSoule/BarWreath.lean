module

public import BeilinsonSoule.BarAverage

/-!
Coinvariants, a group of labelled permutations and its transfer on
homogeneous chains, with the left-translation convention of BarOrbit.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar

open Finset

variable {G I : Type*} [Group G]

/-- Ordinary homogeneous coinvariants, before removing degeneracies. -/
def coin : Chain G →ₗ[ℚ] Chain G := extend (fun w => b (canon w))

@[simp] theorem coin_b (w : List G) : coin (b w) = b (canon w) := eval _ _

theorem coin_trans (g : G) (z : Chain G) : coin (trans g z) = coin z := by
  refine on_words (coin.comp (trans g)) coin ?_ z
  intro w
  simp only [LinearMap.comp_apply, trans_b, coin_b, canon_trans]

theorem norm_coin (z : Chain G) : norm (coin z) = norm z := by
  refine on_words (norm.comp coin) norm ?_ z
  rintro (_|⟨x,t⟩)
  · simp [canon]
  · rw [LinearMap.comp_apply, coin_b, canon]
    rw [← trans_b, norm_trans]

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

theorem through_coin (L : Chain G →ₗ[ℚ] M) (z : Chain G)
    (inv : ∀ g w, L (trans g (b w)) = L (b w)) : L (coin z) = L z := by
  refine on_words (L.comp coin) L ?_ z
  rintro (_|⟨x,t⟩)
  · simp [canon]
  · rw [LinearMap.comp_apply, coin_b, canon, ← trans_b]
    exact inv _ _

theorem coin_d (z : Chain G) : coin (d (coin z)) = coin (d z) := by
  refine through_coin (coin.comp d) z ?_
  intro g w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, trans, ← push_d]
  exact coin_trans _ _

/-- Two inputs in a prescribed subset allow comparison at the same
base point. This avoids choosing a transversal of the group. -/
theorem coin_desc {U : G → Prop} (y : G) (hy : U y) (L : Chain G →ₗ[ℚ] M)
    (inv : ∀ a g, U a → U g → ∀ w : List G,
      L (trans (g*a⁻¹) (b w)) = L (b w))
    {z : Chain G} (support : Over (fun w => ∀ x ∈ w, U x) z) (hz : coin z = 0) : L z = 0 := by
  have eq : L z = (L.comp ((trans y).comp coin)) z := by
    refine support.ext _ _ ?_
    rintro (_|⟨x,t⟩) hw
    · simp [canon, trans_b]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, coin_b, canon, ← trans_b, trans_comp]
      exact (inv x y (hw x (by simp)) hy _).symm
  rw [eq, LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero, map_zero]

@[ext] structure Wreath (I G : Type*) where
  perm : Equiv.Perm I
  shift : I → G

namespace Wreath

instance : Group (Wreath I G) where
  one := ⟨Equiv.refl _, fun _ => 1⟩
  mul x y := ⟨x.perm.trans y.perm, fun i => x.shift i * y.shift (x.perm i)⟩
  inv x := ⟨x.perm.symm, fun i => (x.shift (x.perm.symm i))⁻¹⟩
  one_mul x := by
    ext i
    · rfl
    · exact one_mul _
  mul_one x := by
    ext i
    · rfl
    · exact mul_one _
  mul_assoc x y z := by
    ext i
    · rfl
    · exact mul_assoc _ _ _
  inv_mul_cancel x := by
    ext i
    · exact x.perm.apply_symm_apply _
    · exact inv_mul_cancel _

@[simp] theorem mul_perm (x y : Wreath I G) (i : I) :
    (x*y).perm i = y.perm (x.perm i) := rfl
@[simp] theorem mul_shift (x y : Wreath I G) (i : I) :
    (x*y).shift i = x.shift i * y.shift (x.perm i) := rfl
@[simp] theorem inv_perm (x : Wreath I G) (i : I) :
    (x⁻¹).perm i = x.perm.symm i := rfl
@[simp] theorem inv_shift (x : Wreath I G) (i : I) :
    (x⁻¹).shift i = (x.shift (x.perm.symm i))⁻¹ := rfl

variable [Fintype I]

def transfer : Chain (Wreath I G) →ₗ[ℚ] Chain G :=
  ∑ i : I, push (fun x => x.shift i)

omit [Group G] in
theorem transfer_eq (z : Chain (Wreath I G)) :
    transfer z = ∑ i : I, push (fun x : Wreath I G => x.shift i) z := by
  simp [transfer]

omit [Group G] in
theorem transfer_d (z : Chain (Wreath I G)) : d (transfer z) = transfer (d z) := by
  simp only [transfer_eq, map_sum, push_d]

omit [Group G] in
theorem transfer_len {z : Chain (Wreath I G)} {n : ℕ} (h : Len n z) :
    Len n (transfer z) := by
  rw [transfer_eq]
  apply over_sum
  intro i _
  exact len_push h (fun x : Wreath I G => x.shift i)

theorem transfer_trans (a : Wreath I G) (z : Chain (Wreath I G)) :
    coin (transfer (trans a z)) = coin (transfer z) := by
  rw [transfer_eq, transfer_eq, map_sum, map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp a.perm
    (fun i => coin (push (fun t : Wreath I G => t.shift i) z)))
  apply sum_congr rfl
  intro i _
  rw [trans, push_comp]
  simpa only [trans, push_comp, Function.comp_def, mul_shift] using
    coin_trans (a.shift i) (push (fun t : Wreath I G => t.shift (a.perm i)) z)

theorem transfer_coin (z : Chain (Wreath I G)) :
    coin (transfer (coin z)) = coin (transfer z) :=
  through_coin (coin.comp transfer) z fun g w => transfer_trans g (b w)

end Wreath
end BeilinsonSoule.Bar
