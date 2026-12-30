module

public import BeilinsonSoule.RulingDiagram

/-!
Comparison of the quotient by normal displacement and the quotient by
the action on the curve. The two maps of groups are parameters. Finite
conjugation into the point stabilizer is a geometric input.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane

variable {H A C : Type*} [Group H] [Group A] [Group C]

structure Stabilizing (P : Subgroup H) (act : H →* A) (disp : H →* C) : Prop where
  orbit : ∀ h, ∃ g ∈ P, act g = act h
  over : ∀ x, disp x = 1 → act x = 1
  abelian : ∀ x y, act x = 1 → act y = 1 → disp x * disp y = disp y * disp x
  node : ∀ s : Finset H, (∀ x ∈ s, act x = 1) →
    ∃ h, act h = 1 ∧ ∀ x ∈ s, h⁻¹*x*h ∈ P

namespace Stabilizing

variable {P : Subgroup H} {act : H →* A} {disp : H →* C}
  (D : Stabilizing P act disp)

include D

theorem pointwise (x : H) (hx : act x = 1) :
    ∃ g ∈ P, act g = 1 ∧ disp g = disp x := by
  obtain ⟨h,hh,hs⟩ := D.node {x} (by simpa using hx)
  refine ⟨h⁻¹*x*h,hs x (Finset.mem_singleton_self _),?_,?_⟩
  · rw [map_mul,map_mul,map_inv,hh,hx,inv_one,one_mul,one_mul]
  · rw [map_mul,map_mul,map_inv,mul_assoc,D.abelian x h hx hh,← mul_assoc,
        inv_mul_cancel,one_mul]

theorem same_image (x : H) : ∃ g ∈ P, disp g = disp x := by
  obtain ⟨u,hu,eu⟩ := D.orbit x
  obtain ⟨v,hv,_,ev⟩ := D.pointwise (x*u⁻¹) (by rw [map_mul,map_inv,eu,mul_inv_cancel])
  refine ⟨v*u, P.mul_mem hv hu, ?_⟩
  rw [map_mul,ev,map_mul,map_inv,mul_assoc,inv_mul_cancel,mul_one]

theorem transitive (x : H) : ∃ h g, disp h = 1 ∧ g ∈ P ∧ h*g = x := by
  obtain ⟨g,hg,e⟩ := D.same_image x
  refine ⟨x*g⁻¹,g,?_,hg,?_⟩
  · rw [map_mul,map_inv,e,mul_inv_cancel]
  · rw [mul_assoc,inv_mul_cancel,mul_one]

theorem adjust (s : Finset H) (Z : H → Prop)
    (stable : ∀ h g, Z h → g ∈ P → Z (h*g))
    (h : H) (ok : Z h) (e : ∀ x ∈ s, h⁻¹*x*h ∈ P) :
    ∃ t, disp t = 1 ∧ Z t ∧ ∀ x ∈ s, t⁻¹*x*t ∈ P := by
  obtain ⟨g,hg,eg⟩ := D.same_image h
  refine ⟨h*g⁻¹,?_,stable h _ ok (P.inv_mem hg),?_⟩
  · rw [map_mul,map_inv,eg,mul_inv_cancel]
  · intro x hx
    rw [mul_inv_rev,inv_inv]
    have w := P.mul_mem (P.mul_mem hg (e x hx)) (P.inv_mem hg)
    simpa only [mul_assoc] using w

theorem regular_node (s : Finset H) (hs : ∀ x ∈ s, disp x = 1) :
    ∃ t, disp t = 1 ∧ ∀ x ∈ s, t⁻¹*x*t ∈ P ∧ disp (t⁻¹*x*t) = 1 := by
  obtain ⟨h,_,e⟩ := D.node s (fun x hx => D.over _ (hs x hx))
  obtain ⟨t,ht,_,f⟩ := D.adjust s (fun _ => True) (by simp) h trivial e
  refine ⟨t,ht,?_⟩
  intro x hx
  refine ⟨f x hx,?_⟩
  rw [map_mul,map_mul,map_inv,ht,hs x hx,inv_one,one_mul,one_mul]

end Stabilizing

section Moments

variable {R : Type*} [CommRing R]

/-- Moment difference for a proper plane change at x,y,z. -/
theorem move_moments (m x y z : R) :
    let d := m-x-y-z
    (x+d)+(y+d)+(z+d)-(x+y+z) = 3*((m+d)-m) ∧
    (x+d)^2+(y+d)^2+(z+d)^2-(x^2+y^2+z^2) = (m+d)^2-m^2 := by
  dsimp
  constructor <;> ring

/-- Subtracting the ninefold change of an origin of the plane sum. -/
theorem moment_adjust (p q a b : R) (u : a = 3*(3*p-3*q))
    (v : b = (3*p)^2-(3*q)^2) :
    a - 9*(p-q) = 0 ∧ b - 9*(p^2-q^2) = 0 := by
  rw [u,v]
  constructor <;> ring

end Moments
end BeilinsonSoule.Plane
