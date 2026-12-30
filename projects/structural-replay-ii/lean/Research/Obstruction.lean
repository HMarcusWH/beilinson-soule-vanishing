module

public import Research.Pointed

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Transport

variable {H L : Type} [Group H] [Group L]

/-- At one fixed point a positive iterate cannot have trivial derivative,
while at another it always does. The argument works with any group-valued
representation of the point stabilizer. -/
theorem orbit_infinite (U : Subgroup H) (a b : U) (h : H)
    (conj : b.val = h⁻¹ * a.val * h)
    (D : U →* L) (flat : D b = 1)
    (regular : Function.Injective fun n : ℕ => D a ^ n)
    (c : H) (hc : h⁻¹ * c ∈ U) :
    Function.Injective fun n : ℕ => a.val ^ n * c * (a.val ^ n)⁻¹ := by
  let e : U := ⟨h⁻¹ * c,hc⟩
  have pow (n : ℕ) : (b ^ n).val = h⁻¹ * a.val ^ n * h := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      change (b ^ n).val * b.val = _
      simp only [ih,conj,mul_assoc,mul_inv_cancel_left]
  have val (n : ℕ) : (b^n * e * (a^n)⁻¹).val = h⁻¹ * (a.val ^ n * c * (a.val ^ n)⁻¹) := by
    change (b^n).val * (h⁻¹ * c) * (a.val ^ n)⁻¹ = _
    simp only [pow,mul_assoc,mul_inv_cancel_left]
  intro i j eq
  have r : b^i * e * (a^i)⁻¹ = b^j * e * (a^j)⁻¹ := by
    apply Subtype.ext
    rw [val,val]
    exact congrArg (h⁻¹ * ·) eq
  have d := congrArg D r
  simp only [map_mul,map_inv,map_pow,flat,one_pow,one_mul,mul_right_inj,inv_inj] at d
  exact regular d

theorem virtual_fails (U : Subgroup H) (a b : U) (h : H)
    (conj : b.val = h⁻¹ * a.val * h)
    (D : U →* L) (flat : D b = 1)
    (regular : Function.Injective fun n : ℕ => D a ^ n) :
    ¬ Virtual U := by
  classical
  intro hv
  obtain ⟨c,hc,fin⟩ := hv {a} h (by
    intro x hx
    rw [Finset.mem_singleton.mp hx,← conj]
    exact b.prop)
  let A := Subgroup.closure (↑({a} : Finset U) : Set U)
  have ha : a ∈ A := Subgroup.subset_closure (by simp)
  have inf := Set.infinite_range_of_injective (orbit_infinite U a b h conj D flat regular c hc)
  apply inf
  refine fin.subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨a^n,A.pow_mem ha n⟩,rfl⟩

end BeilinsonSoule.Transport
