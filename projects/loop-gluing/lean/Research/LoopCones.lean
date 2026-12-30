module

public import Research.LoopWords

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Gluing


variable {S A B D T V : Type*} [Fintype S]
variable [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
variable [AddCommGroup D] [Module ℚ D] [AddCommGroup T] [Module ℚ T]
variable [AddCommGroup V] [Module ℚ V]
variable (U : S → A ≃ₗ[ℚ] A) (W : S → B ≃ₗ[ℚ] B)
variable (δ : A →ₗ[ℚ] T) (d : B →ₗ[ℚ] A) (b : D →ₗ[ℚ] B) (p : B →ₗ[ℚ] V)

theorem map_drift (h : ∀ s v, d (W s v)=U s (d v)) (r : S → B) :
    d (drift W r) = drift U (fun s => d (r s)) := by
  simp only [drift,map_sum,map_sub,h]

theorem quotient_drift (h : ∀ s v, p (W s v) = p v) (r : S → B) :
    p (drift W r) = 0 := by
  simp [drift,map_sum,h]

theorem remove_drift (h : ∀ s v, d (W s v)=U s (d v))
    (q : ∀ s v, p (W s v)=p v) (z : B) (r : S → A) (y : S → B)
    (hz : d z=drift U r) (hy : ∀ s, d (y s)=r s) :
    d (z-drift W y)=0 ∧ p (z-drift W y)=p z := by
  have hh : (fun s => d (y s))=r := funext hy
  exact ⟨by rw [map_sub,map_drift U W d h,hh,hz,sub_self],
    by rw [map_sub,quotient_drift W p q,sub_zero]⟩

theorem word_filling (h : ∀ s v, d (W s v)=U s (d v))
    (q : ∀ s v, p (W s v)=p v)
    (first : ∀ x, δ x=0 → ∃ y, d y=x)
    (second : ∀ v, d v=0 → ∃ u, b u=v)
    (z : B) (r : S → A)
    (hz : d z=drift U r) (hr : ∀ s, δ (r s)=0) :
    ∃ u, p (b u)=p z := by
  choose y hy using fun s => first _ (hr s)
  obtain ⟨h0,hp⟩ := remove_drift U W d p h q z r y hz hy
  obtain ⟨u,hu⟩ := second _ h0
  exact ⟨u,by rw [hu,hp]⟩

theorem automatic_cycles (P : S → T ≃ₗ[ℚ] T)
    (sep : ∀ v, drift P v=0 → ∀ s, v s=0)
    (compat : ∀ s v, δ (U s v)=P s (δ v)) (z : B)
    (hz : δ (d z)=0) (r : S → A) (h : d z=drift U r) : ∀ s, δ (r s)=0 := by
  have he := map_drift P U δ compat r
  exact sep _ (by rw [← he,← h,hz])

theorem alternate_mixture (r q : S → A) (z : B)
    (h : drift U r=d z) (g : drift U q=d z) (a c : ℚ) (ac : a+c=1)
    (hδ : ∀ s, a • δ (r s) + c • δ (q s)=0) :
    ∃ t, d z=drift U t ∧ ∀ s, δ (t s)=0 := by
  refine ⟨(fun s => a • r s + c • q s),?_,?_⟩
  · rw [drift_add,drift_scale,drift_scale,h,g,← add_smul,ac,one_smul]
  · intro s
    rw [map_add,map_smul,map_smul,hδ]

theorem correct_by_loop (z : B) (r l : S → A)
    (h : drift U r=d z) (hl : drift U l=0)
    (hδ : ∀ s, δ (r s)=δ (l s)) :
    ∃ t, d z=drift U t ∧ ∀ s, δ (t s)=0 := by
  refine ⟨(fun s => r s - l s),?_,fun s => by rw [map_sub,hδ,sub_self]⟩
  have E := drift_add U (fun s => r s - l s) l
  simp only [sub_add_cancel,h,hl,add_zero] at E
  exact E

end BeilinsonSoule.Gluing
