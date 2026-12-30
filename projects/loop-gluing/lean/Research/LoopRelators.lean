module

public import Research.LoopCones

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Gluing


variable {S J A B T E V D : Type*} [Fintype S]
variable [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
variable [AddCommGroup T] [Module ℚ T] [AddCommGroup E] [Module ℚ E]
variable [AddCommGroup D] [Module ℚ D] [AddCommGroup V] [Module ℚ V]

/- Rotate to another word on a single coefficient. -/
omit [Fintype S] in
theorem finite_return [DecidableEq S] (U : S → A ≃ₗ[ℚ] A)
    (w : List (S × Bool)) (x : A) (hx : walk U w x=x) :
    record U (w++w) x = fun s => (2 : ℚ) • record U w x s := by
  ext s
  rw [record_append,hx,two_smul]

omit [Fintype S] in
theorem half_square [DecidableEq S] (U : S → A ≃ₗ[ℚ] A)
    (w : List (S × Bool)) (x : A) (hx : walk U w x=x) :
    (1/2 : ℚ) • record U (w++w) x = record U w x := by
  rw [finite_return U w x hx]
  funext s
  simp only [Pi.smul_apply,smul_smul]
  norm_num

theorem relator_change (U : S → A ≃ₗ[ℚ] A)
    (δ : A →ₗ[ℚ] T) (E₄ : (J → A) →ₗ[ℚ] (S → A))
    (E₃ : (J → T) →ₗ[ℚ] (S → T))
    (closed : ∀ a, drift U (E₄ a)=0)
    (comm : ∀ a s, δ (E₄ a s)=E₃ (fun j => δ (a j)) s)
    (f : S → A) (a : J → A) (h : ∀ s, δ (f s)=E₃ (fun j => δ (a j)) s) :
    ∃ r, drift U r=drift U f ∧ ∀ s, δ (r s)=0 := by
  refine ⟨fun s => f s - E₄ a s,?_,?_⟩
  · have H := drift_add U (fun s => f s - E₄ a s) (E₄ a)
    simp only [sub_add_cancel,closed,add_zero] at H
    exact H.symm
  · intro s
    rw [map_sub,comm,h,sub_self]

theorem correction (U : S → A ≃ₗ[ℚ] A) (W : S → B ≃ₗ[ℚ] B)
    (e : T →ₗ[ℚ] E) (δ : A →ₗ[ℚ] T) (d : B →ₗ[ℚ] A)
    (b : D →ₗ[ℚ] B) (p : B →ₗ[ℚ] V)
    (E₄ : (J → A) →ₗ[ℚ] (S → A)) (E₃ : (J → T) →ₗ[ℚ] (S → T))
    (closed : ∀ a, drift U (E₄ a)=0)
    (comm : ∀ a s, δ (E₄ a s)=E₃ (fun j => δ (a j)) s)
    (eqv : ∀ s v, d (W s v)=U s (d v)) (coinv : ∀ s v, p (W s v)=p v)
    (tet : ∀ t, e t=0 → ∃ a, δ a=t)
    (pent : ∀ x, δ x=0 → ∃ y, d y=x)
    (six : ∀ v, d v=0 → ∃ u, b u=v)
    (z : B) (f : S → A) (t q : J → T)
    (hz : d z=drift U f) (ht : ∀ s, δ (f s)=E₃ t s)
    (he : ∀ j, e (t j)=e (q j)) (hq : E₃ q=0) :
    ∃ u, p (b u)=p z := by
  choose a ha using fun j => tet (t j - q j) (by rw [map_sub,he,sub_self])
  have ha' : (fun j => δ (a j)) = t - q := funext ha
  have hh : ∀ s, δ (f s)=E₃ (fun j => δ (a j)) s := by
    intro s
    rw [ha',map_sub,hq,sub_zero,ht]
  obtain ⟨r,hr,hδ⟩ := relator_change U δ E₄ E₃ closed comm f a hh
  exact word_filling U W δ d b p eqv coinv pent six z r (hz.trans hr.symm) hδ

theorem replace_presentation (d : T →ₗ[ℚ] E) (D₀ : A →ₗ[ℚ] B)
    (D₁ : T →ₗ[ℚ] B) (d₀ : A →ₗ[ℚ] V)
    (old : A) (good : T) (change : T) (averaged : T)
    (ht : D₀ old=D₁ (good+change)) (hc : d change=0)
    (ha : d good=d averaged) (hq : D₁ averaged=0) :
    ∃ q₀ q₁, d₀ q₀=d₀ old ∧ d q₁=0 ∧ D₀ q₀+D₁ q₁=0 := by
  refine ⟨old,averaged-(good+change),rfl,?_,?_⟩
  · rw [map_sub,map_add,hc,add_zero,ha,sub_self]
  · rw [map_sub,hq,ht]
    abel

theorem paired_term (A₁ : E → T) (α β : ℚ) (u v : E)
    (hu : A₁ (α • u)=α • A₁ u) (hv : A₁ ((-β) • v)=(-β) • A₁ v)
    (h : α • u + β • v = 0) : α • A₁ u + β • A₁ v = 0 := by
  have eq : α • u = (-β) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
  rw [← hu,eq,hv,neg_smul,neg_add_cancel]

end BeilinsonSoule.Gluing
