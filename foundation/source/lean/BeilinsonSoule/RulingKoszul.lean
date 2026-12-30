module

public import BeilinsonSoule.RulingDiagram

/-!
Two anticommuting deletions and an involution exchanging them. Apply
to the direct sum of exterior degrees. The relation in each degree is
obtained by taking its homogeneous component. The Koszul reduction
hypothesis and the geometric input are separated from the identities.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

structure Deletions (M : Type*) [AddCommGroup M] [Module ℚ M] where
  d : M →ₗ[ℚ] M
  e : M →ₗ[ℚ] M
  s : M →ₗ[ℚ] M
  k : M →ₗ[ℚ] M
  dd : ∀ a, d (d a) = 0
  anti : ∀ a, d (e a) = -e (d a)
  ds : ∀ a, d (s a) + s (d a) = a
  es : ∀ a, e (s a) + s (e a) = a
  kk : ∀ a, k (k a) = a
  kd : ∀ a, k (d a) = e (k a)
  ks : ∀ a, k (s a) = s (k a)

namespace Deletions

variable (b : Deletions M)

theorem ke (x : M) : b.k (b.e x) = b.d (b.k x) := by
  have h := b.kd (b.k x)
  rw [b.kk] at h
  rw [← h,b.kk]

theorem skew (x : M) : b.k (b.e (b.d x)) = -b.e (b.d (b.k x)) := by
  rw [b.ke,b.kd,b.anti]

theorem relation (x : M) :
    b.e (b.d (x-b.k x)) - b.k (b.e (b.d (x-b.k x))) = 0 := by
  simp only [map_sub,b.skew,b.kk]
  abel

theorem fixed_primitive (x w : M) (hx : b.d x = b.e w) (hw : b.d w = 0) :
    x + b.k x = b.d (b.s x - b.s (b.k w - w)) +
      b.e (b.k (b.s x) + b.s (b.k w - w)) := by
  have h₁ := b.ds x
  rw [hx] at h₁
  have h₂ := congrArg b.k (b.ds x)
  rw [map_add,b.kd,b.ks (b.d x),hx,b.ke] at h₂
  have h₃ := b.es (b.k w)
  rw [← b.kd,hw,map_zero,map_zero,add_zero] at h₃
  have h₄ := b.ds w
  rw [hw,map_zero,add_zero] at h₄
  have h₅ := b.ds (b.k w)
  have h₆ := b.es w
  rw [map_add,map_sub,map_sub b.s,map_sub b.e,map_sub b.d,h₃,h₄]
  calc
    _ = (b.d (b.s x) + b.s (b.e w)) + (b.e (b.k (b.s x)) + b.s (b.d (b.k w))) := by
      rw [h₁,h₂]
    _ = _ := by
      rw [show b.s (b.e w) = w - b.e (b.s w) by rw [eq_sub_iff_add_eq,add_comm,h₆],
        show b.s (b.d (b.k w)) = b.k w - b.d (b.s (b.k w)) by rw [eq_sub_iff_add_eq,add_comm,h₅]]
      abel

theorem fixed_boundary (x w : M) (hx : b.d x = b.e w) (hw : b.d w = 0) :
    ∃ a : M, b.d (x + b.k x) = b.d (a - b.k a) := by
  let v := b.k (b.s x) + b.s (b.k w - w)
  refine ⟨b.e v,?_⟩
  rw [b.fixed_primitive x w hx hw,map_add b.d,b.dd,zero_add,b.ke,map_sub b.d,b.dd,sub_zero]

/-- It is enough to lift in the ambient module. The primitive need not
have augmentation zero. -/
theorem exact_at (c : M)
    (lift : ∀ z, z = b.d (c + b.k c) → b.d z = 0 → b.e z = 0 →
      ∃ w, z = b.e w ∧ b.d w = 0) :
    b.e (b.d c) - b.k (b.e (b.d c)) = 0 ↔
      ∃ a : M, b.d c = b.d (a - b.k a) := by
  constructor
  · intro h
    let x := c + b.k c
    have hz : b.e (b.d x) = 0 := by
      rw [b.skew,sub_neg_eq_add] at h
      simpa only [x,map_add] using h
    obtain ⟨w,hw,h₀⟩ := lift (b.d x) rfl (b.dd x) hz
    obtain ⟨a,ha⟩ := b.fixed_boundary x w hw h₀
    refine ⟨(1/4:ℚ) • (a+(c+c)),?_⟩
    have hx : b.k x = x := by simp only [x,map_add,b.kk,add_comm]
    rw [hx] at ha
    have four : (a+(c+c)) - b.k (a+(c+c)) =
        (a-b.k a) + ((c-b.k c)+(c-b.k c)) := by
      rw [map_add,map_add]
      abel
    rw [map_smul,← smul_sub,four,map_smul,map_add b.d,← ha]
    have hsum : b.d (x+x) + b.d (c-b.k c+(c-b.k c)) = (4:ℚ) • b.d c := by
      simp only [x,map_add,map_sub]
      rw [show (4:ℚ) = (1+1)+(1+1) by norm_num,add_smul,add_smul,one_smul]
      abel
    rw [hsum,smul_smul]
    norm_num
  · rintro ⟨a,ha⟩
    rw [ha]
    exact b.relation a

/-- Allow paired reflected columns as well as fixed basis vectors.
This proves an equality of images for the enlarged collection. -/
theorem enlarged (z : M)
    (lift : b.k z = -z → b.d z = 0 → b.e z = 0 →
      ∃ w, z = b.e w ∧ b.d w = 0) :
    (b.k z = -z ∧ b.d z = 0) ↔
      ∃ v, b.k v = v ∧ b.d (b.e v) = z := by
  constructor
  · rintro ⟨hk,hd⟩
    have he : b.e z = 0 := by
      have h := b.kd z
      rw [hd,map_zero,hk,map_neg] at h
      exact neg_eq_zero.mp h.symm
    obtain ⟨w,hw,h₀⟩ := lift hk hd he
    have hw' : b.d (b.s w) = w := by simpa only [h₀,map_zero,add_zero] using b.ds w
    have hv : b.d (b.e (b.s w)) = -z := by rw [b.anti,hw',hw]
    have hv' : b.d (b.e (b.k (b.s w))) = -z := by
      have h := congrArg b.k hv
      rw [b.kd,b.ke,map_neg,hk,neg_neg] at h
      rw [b.anti,h]
    refine ⟨(-1/2:ℚ) • (b.s w + b.k (b.s w)),?_,?_⟩
    · rw [map_smul,map_add,b.kk,add_comm]
    · rw [map_smul,map_add,map_smul,map_add,hv,hv',← neg_add,smul_neg,← neg_smul]
      rw [← two_smul ℚ z,smul_smul]
      norm_num
  · rintro ⟨v,hv,rfl⟩
    rw [b.kd,b.ke,hv,b.dd,b.anti,neg_neg]
    exact ⟨rfl,rfl⟩

end Deletions
end BeilinsonSoule.Plane
