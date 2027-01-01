import PoleSpecial

/-!
Extending an automorphism along a split injection.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


variable {A B C : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C]


structure Port (F A B : Type) [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] where
  enter : A →ₗ[F] B
  leave : B →ₗ[F] A
  back : ∀ x, leave (enter x) = x

def putAt (s : Port F A B) (u : Module.End F A) : Module.End F B :=
  1 + s.enter.comp ((u-1).comp s.leave)

theorem putAt_apply (s : Port F A B) (u : Module.End F A) (x : B) :
    putAt s u x = x + s.enter (u (s.leave x) - s.leave x) := rfl

theorem putAt_one (s : Port F A B) : putAt s 1 = 1 := by
  apply LinearMap.ext
  intro x
  simp [putAt_apply]

theorem putAt_mul (s : Port F A B) (u v : Module.End F A) :
    putAt s (u*v) = putAt s u * putAt s v := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply,putAt_apply,putAt_apply,putAt_apply,Module.End.mul_apply,
    map_add,s.back,add_sub_cancel,add_assoc,← map_add]
  congr 2
  abel

def extend (s : Port F A B) : (Module.End F A)ˣ →* (Module.End F B)ˣ where
  toFun u := ⟨putAt s u.val,putAt s u.inv,
    by rw [← putAt_mul,u.val_inv,putAt_one],by rw [← putAt_mul,u.inv_val,putAt_one]⟩
  map_one' := Units.ext (putAt_one _)
  map_mul' u v := Units.ext (putAt_mul _ _ _)

theorem extend_val (s : Port F A B) (u : (Module.End F A)ˣ) :
    (extend s u).val = putAt s u.val := rfl

theorem putAt_diff (s : Port F A B) (u v : Module.End F A) :
    putAt s u - putAt s v = s.enter.comp ((u-v).comp s.leave) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sub_apply,putAt_apply,LinearMap.comp_apply,map_sub]
  abel

def link (s : Port F A B) (t : Port F B C) : Port F A C where
  enter := t.enter.comp s.enter
  leave := s.leave.comp t.leave
  back x := by simp only [LinearMap.comp_apply,t.back,s.back]

theorem extend_link (s : Port F A B) (t : Port F B C) (u : (Module.End F A)ˣ) :
    extend t (extend s u) = extend (link s t) u := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  simp only [extend_val,putAt_apply,link,LinearMap.comp_apply,add_sub_cancel_left]

theorem tiny_extend (s : Port F A B) (u v : (Module.End F A)ˣ) (hu : Tiny (u.val-v.val)) :
    Tiny ((extend s u).val-(extend s v).val) := by
  rw [extend_val,extend_val,putAt_diff]
  exact tiny_post _ (tiny_pre hu _)

#print axioms putAt_apply
#print axioms putAt_one
#print axioms putAt_mul
#print axioms extend_val
#print axioms putAt_diff
#print axioms extend_link
#print axioms tiny_extend

end WeightProof.Pole
