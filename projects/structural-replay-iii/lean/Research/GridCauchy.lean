module

public import Research.GridCuts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

open Finset Submodule

variable {G V : Type*} [CommGroup G] [AddCommGroup V] [Module ℚ V]
variable {U : G → Prop} {f : G → V}

def Rich (U : G → Prop) : Prop :=
  ∀ s : Finset G, ∃ t, ∀ b ∈ s, U (b*t)

def WeakRect (U : G → Prop) (f : G → V) : Prop :=
  ∀ s a b, U a → U (s*a) → U b → U (s*b) → U (s*a*b) →
    f (s*a)-f a=f (s*b)-f b

theorem outside (hu : Rich U) (x y z : G) : ∃ t, U t ∧ U (x*t) ∧ U (y*t) ∧ U (z*t) := by
  classical
  obtain ⟨t,h⟩ := hu {1,x,y,z}
  exact ⟨t,by simpa using h 1 (by simp), h x (by simp), h y (by simp), h z (by simp)⟩

omit [Module ℚ V] in
theorem remove_exception (hu : Rich U) (hf : WeakRect U f)
    {s a b : G} (ha : U a) (hsa : U (s*a)) (hb : U b) (hsb : U (s*b)) :
    f (s*a)-f a=f (s*b)-f b := by
  obtain ⟨t,ht,hs,hat,hbt⟩ := outside hu s (s*a) (s*b)
  exact (hf s a t ha hsa ht hs hat).trans (hf s b t hb hsb ht hs hbt).symm

omit [Module ℚ V] in
theorem general_increment (hu : Rich U) (hf : WeakRect U f) :
    ∃ ψ : G → V, (∀ s t, U t → U (s*t) → ψ s = f (s*t)-f t) ∧
      (∀ s r, ψ (s*r) = ψ s + ψ r) := by
  choose t ht using (fun s => outside hu s s s)
  let ψ := fun s => f (s*t s)-f (t s)
  have he (s z : G) (hz : U z) (hs : U (s*z)) : ψ s = f (s*z)-f z :=
    remove_exception hu hf (ht s).1 (ht s).2.1 hz hs
  refine ⟨ψ,he,?_⟩
  intro s r
  obtain ⟨a,ha,hr,h,_⟩ := outside hu r (s*r) s
  rw [he _ _ ha h, he s (r*a) hr (by rwa [← mul_assoc]),he _ _ ha hr, mul_assoc]
  abel

theorem inversion_fixes (hu : Rich U) (hf : WeakRect U f)
    (hi : ∀ a, U a → U a⁻¹) (hfi : ∀ a, U a → f a⁻¹ = - f a) :
    ∃ ψ : G → V, (∀ s, U s → ψ s = f s) ∧ (∀ s r, ψ (s*r) = ψ s + ψ r) := by
  obtain ⟨ψ,hp,hm⟩ := general_increment hu hf
  have hzero : ψ 1 = 0 := by
    have H := hm 1 1
    rw [one_mul] at H
    exact (add_eq_left.mp H.symm)
  refine ⟨ψ,?_,hm⟩
  intro s hs
  have hinv : ψ s⁻¹ = -ψ s := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hm,inv_mul_cancel,hzero]
  have c (a b : G) (ha : U a) (hb : U b) : ψ b-ψ a=f b-f a := by
    have hh : b*a⁻¹*a=b := by rw [mul_assoc,inv_mul_cancel,mul_one]
    have H := hp (b*a⁻¹) a ha (by rwa [hh])
    rw [hh,hm, show ψ a⁻¹ = -ψ a by
      apply eq_neg_of_add_eq_zero_left
      rw [← hm,inv_mul_cancel,hzero], ← sub_eq_add_neg] at H
    exact H
  have H := c _ _ (hi s hs) hs
  rw [hinv,hfi _ hs,sub_neg_eq_add,sub_neg_eq_add] at H
  exact (half_double _).symm.trans ((congrArg (fun w : V => (2:ℚ)⁻¹ • w) H).trans
    (half_double _))

end BeilinsonSoule.Grids
