module

public import Research.GridBoxes

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

section

variable {B A : Type*} [AddCommGroup B] [AddCommGroup A] [Module ℚ B] [Module ℚ A]
variable (X Y : B →ₗ[ℚ] A)

def Simul (b : B) : Prop := X b=0 ∧ Y b=0

theorem simultaneous_iff {b : B} :
    Simul X Y b ↔ (X+Y) b=0 ∧ X b=0 := by
  simp only [Simul,LinearMap.add_apply]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨by rw [h,g,add_zero],h⟩
  · rintro ⟨h,g⟩
    exact ⟨g,by simpa [g] using h⟩

theorem same_images (h : ∀ b, ∃ p, (X+Y) p=0 ∧ X p=X b) :
    Y '' {b | X b=0} = Set.range (X+Y) := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    change X b=0 at hb
    exact ⟨b,by simp [hb]⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨p,hp,hx⟩ := h b
    have H : X (b-p)=0 := by rw [map_sub,hx,sub_self]
    refine ⟨b-p,H,?_⟩
    calc
      _ = (X+Y) (b-p) := by simp [H]
      _ = _ := by rw [map_sub,hp,sub_zero]

variable {E : Type*} [AddCommGroup E] [Module ℚ E] (ρ : B →ₗ[ℚ] E)

theorem residual_class (m : B) (h : X m=0) :
    (∃ n, ρ n=ρ m ∧ Simul X Y n) ↔
    ∃ c, ρ c=0 ∧ X c=0 ∧ Y c=Y m := by
  constructor
  · rintro ⟨n,hρ,hx,hy⟩
    exact ⟨m-n,by rw [map_sub,hρ,sub_self],by rw [map_sub,h,hx,sub_zero],
      by rw [map_sub,hy,sub_zero]⟩
  · rintro ⟨c,hρ,hx,hy⟩
    exact ⟨m-c,by rw [map_sub,hρ,sub_zero],by rw [map_sub,h,hx,sub_zero],
      by rw [map_sub,hy,sub_self]⟩

end

section

variable {B B' A A' : Type*} [AddCommGroup B] [AddCommGroup B']
    [AddCommGroup A] [AddCommGroup A'] [Module ℚ B] [Module ℚ B']
    [Module ℚ A] [Module ℚ A']
variable {X Y : B →ₗ[ℚ] A} {X' Y' : B' →ₗ[ℚ] A'}
variable {d : B' →ₗ[ℚ] B} {δ : A' →ₗ[ℚ] A}

/-- Local exactness at the degree of the cycle gives a simultaneous representative. -/
theorem move_cycle (hx : ∀ b, X (d b)=δ (X' b)) (hy : ∀ b, Y (d b)=δ (Y' b))
    (sur : ∀ a, ∃ p, (X'+Y') p=0 ∧ X' p=X' a)
    (b : B) (hb : (X+Y) b=0) (h : ∃ a, δ (X' a)=X b) :
    ∃ p, (X'+Y') p=0 ∧ Simul X Y (b-d p) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨p,hp,he⟩ := sur a
  refine ⟨p,hp,(simultaneous_iff X Y).mpr ⟨?_,?_⟩⟩
  · rw [map_sub,hb,LinearMap.add_apply,hx,hy,← map_add,← LinearMap.add_apply,hp,
      map_zero,sub_zero]
  · rw [map_sub,hx,he,ha,sub_self]

theorem move_witness (hx : ∀ b, X (d b)=δ (X' b)) (hy : ∀ b, Y (d b)=δ (Y' b))
    (sur : ∀ a, ∃ p, (X'+Y') p=0 ∧ X' p=X' a)
    (b : B) (hb : (X+Y) b=0) (h : ∃ a, δ (X' a)=X b)
    {C : Type*} [AddCommGroup C] [Module ℚ C] (e : B →ₗ[ℚ] C)
    (hde : ∀ b, e (d b)=0) :
    ∃ w, Simul X Y w ∧ e w=e b := by
  obtain ⟨p,_,hw⟩ := move_cycle hx hy sur b hb h
  exact ⟨b-d p,hw,by rw [map_sub,hde,sub_zero]⟩

end

end BeilinsonSoule.Grids
