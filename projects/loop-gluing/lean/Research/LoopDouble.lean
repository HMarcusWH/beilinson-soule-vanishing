module

public import Research.LoopTree

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Gluing


/- Diagonal terms X₀, X₁, X₂, X₃ have vertical degrees 4,3,2,1.
   D is vertical, H is horizontal, and U is horizontal one row above H. -/
variable {X₀ X₁ X₂ X₃ P₀ P₁ P₂ P₃ Y₀ Y₁ Y₂ Y₃ Z : Type*}
variable [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
variable [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup P₃]
variable [AddCommGroup Y₀] [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup Y₃]
variable [AddCommGroup Z]

theorem descend (A : P₀ →+ Z) (B : P₁ →+ Z)
    (H : X₁ →+ P₀) (D : X₁ →+ P₁) (K : X₂ →+ P₁)
    (comm : ∀ a, A (H a) = B (D a))
    (hex : ∀ t, B t=0 → ∃ z, K z=t) (x : X₁) (c : A (H x)=0) :
    ∃ z, D x=K z := by
  obtain ⟨z,hz⟩ := hex _ ((comm x).symm.trans c)
  exact ⟨z,hz.symm⟩

theorem top_injective (A : P₂ →+ Z) (B : P₃ →+ Z)
    (H : X₃ →+ P₂) (D : X₃ →+ P₃)
    (comm : ∀ a, A (H a)=B (D a))
    (inj : Function.Injective B) (x : X₃) (c : A (H x)=0) : D x=0 := by
  apply inj
  rw [map_zero,← comm,c]

theorem three_trees
    (D₀ : X₀ →+ P₀) (D₁ : X₁ →+ P₁) (D₂ : X₂ →+ P₂) (D₃ : X₃ →+ P₃)
    (H₁ : X₁ →+ P₀) (H₂ : X₂ →+ P₁) (H₃ : X₃ →+ P₂)
    (U₁ : Y₁ →+ X₀) (U₂ : Y₂ →+ X₁) (U₃ : Y₃ →+ X₂)
    (d₀ : Y₀ →+ X₀) (d₁ : Y₁ →+ X₁) (d₂ : Y₂ →+ X₂) (d₃ : Y₃ →+ X₃)
    (p : X₀ →+ Z)
    (c₁ : ∀ a, D₀ (U₁ a)=H₁ (d₁ a)) (c₂ : ∀ a, D₁ (U₂ a)=H₂ (d₂ a))
    (c₃ : ∀ a, D₂ (U₃ a)=H₃ (d₃ a))
    (h₁ : ∀ a, p (U₁ a)=0) (h₂ : ∀ a, H₁ (U₂ a)=0) (h₃ : ∀ a, H₂ (U₃ a)=0)
    (f₀ : ∀ a, D₀ a=0 → ∃ y, p (d₀ y)=p a)
    (f₁ : ∀ a, D₁ a=0 → ∃ y, d₁ y=a)
    (f₂ : ∀ a, D₂ a=0 → ∃ y, d₂ y=a)
    (f₃ : ∀ a, D₃ a=0 → ∃ y, d₃ y=a)
    (x₀ : X₀) (x₁ : X₁) (x₂ : X₂) (x₃ : X₃)
    (b₀ : D₀ x₀=H₁ x₁) (b₁ : D₁ x₁=H₂ x₂)
    (b₂ : D₂ x₂=H₃ x₃) (b₃ : D₃ x₃=0) :
    ∃ y, p (d₀ y)=p x₀ := by
  obtain ⟨y₃,hy₃⟩ := f₃ x₃ b₃
  obtain ⟨a₂,ha₂,hp₂⟩ := return_edge U₃ d₃ D₂ H₃ c₃ H₂ h₃ x₂ x₃ b₂ y₃ hy₃
  obtain ⟨y₂,hy₂⟩ := f₂ a₂ ha₂
  obtain ⟨a₁,ha₁,hp₁⟩ := return_edge U₂ d₂ D₁ H₂ c₂ H₁ h₂ x₁ a₂
    (b₁.trans hp₂.symm) y₂ hy₂
  obtain ⟨y₁,hy₁⟩ := f₁ a₁ ha₁
  obtain ⟨a₀,ha₀,hp₀⟩ := return_edge U₁ d₁ D₀ H₁ c₁ p h₁ x₀ a₁
    (b₀.trans hp₁.symm) y₁ hy₁
  obtain ⟨y₀,hy₀⟩ := f₀ a₀ ha₀
  exact ⟨y₀,hy₀.trans hp₀⟩

end BeilinsonSoule.Gluing
