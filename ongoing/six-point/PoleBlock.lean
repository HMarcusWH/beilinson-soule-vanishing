import PoleSplit

/-!
An automorphism of one vector space in the first block of the quotient model.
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


def initial (F B : Type) [Field F] [AddCommGroup B] [Module F B] :
    Port F B (Rail B) where
  enter := LinearMap.single F (fun _ => B) 0
  leave := LinearMap.proj 0
  back x := by
    change (Pi.single 0 x : ℕ → B) 0 = x
    rw [Pi.single_apply,ite_eq_left rfl]

theorem initial_enter (b : B) (i : ℕ) :
    (initial F B).enter b i = if i=0 then b else 0 := by
  change (Pi.single 0 b : ℕ → B) i = _
  rw [Pi.single_apply]

theorem initial_leave (x : Rail B) : (initial F B).leave x = x 0 := rfl

theorem initial_wide (g : (Module.End F B)ˣ) :
    Wide ((extend (initial F B) g).val-1) := by
  rw [extend_val,putAt,add_sub_cancel_left]
  refine ⟨1,?_,?_⟩
  · apply LinearMap.ext
    intro x
    funext i
    simp only [Module.End.mul_apply,Socket.cut_apply,LinearMap.comp_apply,initial_enter]
    by_cases h : i=0 <;> simp [h]
  · apply LinearMap.ext
    intro x
    simp [Module.End.mul_apply,LinearMap.comp_apply,initial_leave,Socket.cut_apply]

def block (F B : Type) [Field F] [AddCommGroup B] [Module F B] :
    (Module.End F B)ˣ →* Big F B :=
  (extend (initial F B)).codRestrict (blocks F B) initial_wide

theorem block_val (g : (Module.End F B)ˣ) :
    (block F B g).val = extend (initial F B) g := rfl

theorem block_same (g h : (Module.End F B)ˣ) (he : Tiny (g.val-h.val)) :
    collapse F B (block F B g) = collapse F B (block F B h) :=
  collapse_eq.mpr (tiny_extend _ _ _ he)

def constants (s : Port F A B) [Module.Finite F A] :
    (Module.End F A)ˣ →* (collapse F B).ker :=
  ((block F B).comp (extend s)).codRestrict _ (by
    intro g
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply]
    have h : Tiny ((extend s g).val-1) := by
      rw [extend_val,putAt,add_sub_cancel_left]
      exact tiny_post _ (tiny_cod _)
    rw [block_same _ 1 h,map_one,map_one])

theorem constants_val (s : Port F A B) [Module.Finite F A] (g : (Module.End F A)ˣ) :
    (constants s g).val = block F B (extend s g) := rfl

#print axioms initial_enter
#print axioms initial_leave
#print axioms initial_wide
#print axioms block_val
#print axioms block_same
#print axioms constants_val

end WeightProof.Pole
