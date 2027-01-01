import PoleTrace

/-!
Restricting a finite witness to a stabilizer and its finite-dimensional space.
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


open PolyRep Stable
open Matrix WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


variable {G B : Type} [Group G] [AddCommGroup B] [Module F B] {k d : ℕ}

open WeightProof.OneCycle

theorem restrict_zero {H : Type} [Group H] {f : H →* G} (x : Hom H d)
    (hx : fwd d f x = 0) :
    ∃ S : Finset G, ∀ (U : Subgroup G), (∀ g ∈ S, g ∈ U) →
      ∀ p : H →* U, U.subtype.comp p = f → fwd d p x = 0 := by
  obtain ⟨y,rfl⟩ := cl_surj d x
  rw [fwd_cl,cl_zero] at hx
  obtain ⟨w,hw,he⟩ := hx
  refine ⟨labels w,?_⟩
  intro U hu p hp
  let r : G → U := fun a => if h : a ∈ U then ⟨a,h⟩ else 1
  have hr : Function.LeftInverse r U.subtype := by
    intro a
    change (if h : a.val ∈ U then (⟨a.val,h⟩ : U) else 1) = a
    rw [dite_eq_left a.prop]
  have h1 : r 1 = 1 := by rw [← map_one U.subtype]; exact hr 1
  have hy : push U.subtype (send r w) = w := by
    change send U.subtype (send r w) = w
    rw [send_send]
    refine send_fixed _ w fun a ha => ?_
    have h := hu a ha
    change U.subtype (r a) = a
    rw [show r a = ⟨a,h⟩ from dite_eq_left h]
    rfl
  rw [fwd_cl,cl_zero]
  refine ⟨send r w,send_graded r h1 hw,?_⟩
  apply push_inj U.subtype r hr
  rw [← bd_push,hy,he]
  change push f y.val = push U.subtype (push p y.val)
  rw [push_push,hp]

omit [Group G] in
theorem finite_envelope (a : (Fin m → F) →ₗ[F] B) (S : Finset G) (f : G → Module.End F B)
    (hf : ∀ g, Tiny (f g)) :
    ∃ V : Submodule F B, V.FG ∧ a.range ≤ V ∧ ∀ g ∈ S, (f g).range ≤ V := by
  induction S using Finset.induction_on with
  | empty => exact ⟨a.range,tiny_dom _,le_rfl,by simp⟩
  | @insert g S hg ih =>
    obtain ⟨V,hV,ha,hk⟩ := ih
    refine ⟨V ⊔ (f g).range,hV.sup (hf g),ha.trans le_sup_left,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact le_sup_right
    exact (hk b hb).trans le_sup_left

#print axioms restrict_zero
#print axioms finite_envelope

end WeightProof.Pole
