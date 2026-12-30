module

public import Research.FaceDescent
public import Mathlib.Tactic.Module

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Relations


variable {S J A B C : Type*}
variable [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
variable [AddCommGroup C] [Module ℚ C]

def change (K : A ≃ₗ[ℚ] A) (a : A) := a-K a
def carrier (K h : A ≃ₗ[ℚ] A) (v w : A) := v + change K (h w)
def merged (P D : A →ₗ[ℚ] B) (K h : A ≃ₗ[ℚ] A) (x : A) :=
  P x + (1/2 : ℚ) • D (h.symm (change K x))

theorem anti (K : A ≃ₗ[ℚ] A) (hk : ∀ a, K (K a)=a) (a : A) :
    K (change K a) = -change K a := by
  rw [change,map_sub,hk]
  abel

theorem preserves (K h : A ≃ₗ[ℚ] A) (P : A →ₗ[ℚ] B)
    (hp : ∀ x, P (K x)=P x) (v w : A) :
    P (carrier K h v w)=P v := by
  rw [carrier,change,map_add,map_sub,hp,sub_self,add_zero]

theorem decode (K h : A ≃ₗ[ℚ] A) (k : A ≃ₗ[ℚ] A)
    (hk : ∀ a, K (K a)=a) (hc : ∀ a, K (h a)=h (k a))
    (v w : A) (hv : K v=v) :
    h.symm (change K (carrier K h v w)) = (2 : ℚ) • (w-k w) := by
  have E : change K (carrier K h v w) = (2 : ℚ) • change K (h w) := by
    unfold carrier
    rw [show change K (v+change K (h w)) =
       (v+change K (h w))-K (v+change K (h w)) from rfl,map_add,hv,anti K hk,two_smul]
    abel
  rw [E,map_smul,change,hc,map_sub,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

theorem local_merge (P D : A →ₗ[ℚ] B)
    (K h k : A ≃ₗ[ℚ] A)
    (hk : ∀ a, K (K a)=a) (hc : ∀ a, K (h a)=h (k a))
    (hp : ∀ x, P (K x)=P x) (v w : A) (hv : K v=v) :
    merged P D K h (carrier K h v w) = P v + D (w-k w) := by
  rw [merged,preserves K h P hp,decode K h k hk hc v w hv,map_smul,smul_smul]
  norm_num

theorem carrier_closed (K h : A ≃ₗ[ℚ] A) (d : A →ₗ[ℚ] C)
    (hK : ∀ a, d a=0 → d (K a)=0)
    (hh : ∀ a, d a=0 → d (h a)=0)
    (v w : A) (hv : d v=0) (hw : d w=0) :
    d (carrier K h v w)=0 := by
  rw [carrier,change,map_add,map_sub,hv,hh _ hw,hK _ (hh _ hw)]
  abel

theorem weighted (P D : A →ₗ[ℚ] B) (K h : A ≃ₗ[ℚ] A)
    (n : ℚ) (hn : n≠0) (x : A) :
    n • merged P D K h (n⁻¹ • x) = merged P D K h x := by
  simp only [merged,change,map_smul,← smul_sub]
  rw [smul_comm (1/2 : ℚ) n⁻¹,← smul_add,smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem compress (P D : J → A →ₗ[ℚ] B) (K h k : J → A ≃ₗ[ℚ] A)
    (hk : ∀ j a, K j (K j a)=a)
    (hc : ∀ j a, K j (h j a)=h j (k j a))
    (hp : ∀ j x, P j (K j x)=P j x)
    (v : J → A) (w : A) (hv : ∀ j, K j (v j)=v j)
    (selected : Finset J) (other target : B)
    (s : other + (∑ j ∈ selected, P j (v j)) +
      (∑ j ∈ selected, D j (w-k j w))=target) :
    other + (∑ j ∈ selected, merged (P j) (D j) (K j) (h j)
      (carrier (K j) (h j) (v j) w))=target := by
  have E := fun j => local_merge (P j) (D j) (K j) (h j) (k j)
    (hk j) (hc j) (hp j) (v j) w (hv j)
  simp_rw [E,Finset.sum_add_distrib,← add_assoc]
  exact s

end BeilinsonSoule.Relations
