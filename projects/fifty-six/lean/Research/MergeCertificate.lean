module

public import Research.PrefixWords

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Relations


variable {G J I A B C : Type*} [Group G] [Fintype J] [DecidableEq J]
variable [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
variable [AddCommGroup C] [Module ℚ C]
variable (rho : G → A →+ A)
variable (mul_rho : ∀ a b t, rho (a*b) t=rho a (rho b t))
variable (one_rho : ∀ t, rho 1 t=t)
variable (p : J → G) (k : J → A ≃ₗ[ℚ] A)
variable (rep : ∀ j t, rho (p j) t=k j t)
variable (list : I → List J) (M : I → A →ₗ[ℚ] B) (c : I → ℚ) (T : Finset I)
variable (D : J → A →ₗ[ℚ] B)
variable (derived : ∀ j x, D j x=∑ i ∈ T, (-c i) • M i (emit p rho j (list i) x))

include mul_rho one_rho rep derived in
theorem factor_word (x : A) :
    (∑ j, D j (x-k j x))=
    ∑ i ∈ T, c i • (M i (rho (product p (list i)) x)-M i x) := by
  simp_rw [derived,← rep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum,← map_sum,prefix_sum rho mul_rho one_rho p,
    map_sub,neg_smul,← smul_neg,neg_sub]

include mul_rho one_rho rep derived in
theorem compress_certificate
    (P : J → A →ₗ[ℚ] B) (K h : J → A ≃ₗ[ℚ] A)
    (hk : ∀ j a, K j (K j a)=a)
    (hc : ∀ j a, K j (h j a)=h j (k j a))
    (hp : ∀ j x, P j (K j x)=P j x)
    (v : J → A) (w : A) (hv : ∀ j, K j (v j)=v j)
    (other target : B) (L : A →ₗ[ℚ] B)
    (identity : L w=∑ i ∈ T, c i • (M i (rho (product p (list i)) w)-M i w))
    (s : other + (∑ j, P j (v j)) + L w=target)
    (n : ℚ) (hn : n≠0)
    (d : A →ₗ[ℚ] C)
    (hK : ∀ j a, d a=0 → d (K j a)=0)
    (hh : ∀ j a, d a=0 → d (h j a)=0)
    (dv : ∀ j, d (v j)=0) (dw : d w=0) :
    ∃ z : J → A, (∀ j, d (z j)=0) ∧
       other + (∑ j, n • merged (P j) (D j) (K j) (h j) (z j))=target := by
  refine ⟨fun j => n⁻¹ • carrier (K j) (h j) (v j) w,?_,?_⟩
  · intro j
    rw [map_smul,carrier_closed (K j) (h j) d (hK j) (hh j) (v j) w (dv j) dw,
      smul_zero]
  · have eq := fun j => weighted (P j) (D j) (K j) (h j) n hn
    simp_rw [eq]
    apply compress P D K h k hk hc hp v w hv Finset.univ other target
    rw [factor_word rho mul_rho one_rho p k rep list M c T D derived w,← identity]
    exact s

end BeilinsonSoule.Relations
