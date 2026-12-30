module

public import Mathlib.Algebra.Module.Injective
public import BeilinsonSoule.SixDistribution

/-!
Symmetric cocycles on any abelian group with values in the rationals
are coboundaries. We integrate without choosing generators of the
abelian group.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Six

theorem rational_baer : Module.Baer ℤ ℚ := by
  intro I f
  by_cases a : ∃ t : I, (t : ℤ) ≠ 0
  · obtain ⟨t,ht⟩ := a
    refine ⟨(LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (f t / (t : ℤ)),?_⟩
    intro x hx
    let u : I := ⟨x,hx⟩
    have e : x • t = (t : ℤ) • u := by
      ext
      simp [u,mul_comm]
    have h := congrArg f e
    rw [map_smul,map_smul,zsmul_eq_mul,zsmul_eq_mul] at h
    change x • (f t / (t : ℤ)) = f u
    rw [zsmul_eq_mul,← mul_div_assoc,div_eq_iff (by exact_mod_cast ht : ((t : ℤ) : ℚ) ≠ 0)]
    exact h.trans (mul_comm _ _)
  · refine ⟨0,fun x hx => ?_⟩
    have h : (⟨x,hx⟩ : I) = 0 := Subtype.ext (by
      by_contra hn
      exact a ⟨⟨x,hx⟩,hn⟩)
    simp [h]

variable {G : Type*} [AddCommGroup G]

structure SymCocycle (G : Type*) [AddCommGroup G] where
  val : G → G → ℚ
  norm : ∀ x, val 0 x = 0
  sym : ∀ x y, val x y = val y x
  coc : ∀ x y z, val x y + val (x+y) z = val x (y+z) + val y z

namespace SymCocycle

@[ext] structure Extension (b : SymCocycle G) where
  fst : ℚ
  snd : G

variable (b : SymCocycle G)

instance : Add b.Extension := ⟨fun x y => ⟨x.fst+y.fst+b.val x.snd y.snd, x.snd+y.snd⟩⟩
instance : Zero b.Extension := ⟨⟨0,0⟩⟩
instance : Neg b.Extension := ⟨fun x => ⟨-x.fst-b.val (-x.snd) x.snd,-x.snd⟩⟩

instance : AddCommGroup b.Extension where
  add_assoc := by
    rintro ⟨x,a⟩ ⟨y,c⟩ ⟨z,d⟩
    refine Extension.ext ?_ (add_assoc a c d)
    change x+y+b.val a c+z+b.val (a+c) d = x+(y+z+b.val c d)+b.val a (c+d)
    linarith [b.coc a c d]
  add_comm := by
    rintro ⟨x,a⟩ ⟨y,c⟩
    refine Extension.ext ?_ (add_comm a c)
    change x+y+b.val a c = y+x+b.val c a
    rw [b.sym a c, add_comm x y]
  zero_add := by
    rintro ⟨x,a⟩
    refine Extension.ext ?_ (zero_add a)
    change 0+x+b.val 0 a = x
    simp [b.norm]
  add_zero := by
    rintro ⟨x,a⟩
    refine Extension.ext ?_ (add_zero a)
    change x+0+b.val a 0 = x
    rw [b.sym a 0,b.norm,add_zero,add_zero]
  neg_add_cancel := by
    rintro ⟨x,a⟩
    refine Extension.ext ?_ (neg_add_cancel a)
    change -x-b.val (-a) a+x+b.val (-a) a = 0
    abel
  nsmul := nsmulRec
  zsmul := zsmulRec

def includeQ : ℚ →+ b.Extension where
  toFun x := ⟨x,0⟩
  map_zero' := rfl
  map_add' x y := by
    change Extension.mk (b:=b) (x+y) 0 = Extension.mk (x+y+b.val 0 0) (0+0)
    simp [b.norm]

theorem integrate : ∃ g : G → ℚ, ∀ x y, g x + g y - g (x+y) = b.val x y := by
  have inj : Function.Injective b.includeQ := by
    intro x y e
    exact congrArg Extension.fst e
  obtain ⟨s,hs⟩ := rational_baer.extension_property_addMonoidHom b.includeQ inj (AddMonoidHom.id ℚ)
  refine ⟨fun x => s ⟨0,x⟩,?_⟩
  intro x y
  have e : (⟨0,x⟩ : b.Extension) + ⟨0,y⟩ = b.includeQ (b.val x y) + ⟨0,x+y⟩ := by
    change Extension.mk (b:=b) (0+0+b.val x y) (x+y) =
      Extension.mk (b.val x y+0+b.val 0 (x+y)) (0+(x+y))
    simp [b.norm]
  have h : s (b.includeQ (b.val x y)) = b.val x y := DFunLike.congr_fun hs _
  dsimp only
  rw [← map_add,e,map_add,h,add_sub_cancel_right]

theorem integrate_odd (odd : ∀ x y, b.val (-x) (-y) = -b.val x y) :
    ∃ g : G → ℚ, (∀ x, g (-x) = -g x) ∧ ∀ x y, g x + g y - g (x+y) = b.val x y := by
  obtain ⟨g,hg⟩ := b.integrate
  refine ⟨fun t => (g t-g (-t))/2, fun t => by simp only [neg_neg]; ring,?_⟩
  intro x y
  have e := hg (-x) (-y)
  rw [odd,← neg_add] at e
  dsimp only
  linarith [hg x y]

end SymCocycle
end BeilinsonSoule.Six
