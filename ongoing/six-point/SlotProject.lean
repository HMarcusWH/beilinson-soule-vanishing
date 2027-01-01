import SlotCopies

/-!
An addition satisfying local conjugacy descends through a surjective homomorphism.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]


open WeightProof.Pass

variable {H G P U : Type} [Group H] [Group G] [Group P] [Group U]

theorem local_surjection (π : G →* P) (f : H →* U) (hf : Function.Surjective f)
    {r s : H →* G} {a b : U →* P} (hr : ∀ x, π (r x) = a (f x))
    (hs : ∀ x, π (s x) = b (f x)) (h : Locally r s) : Locally a b := by
  intro S
  choose v hv using hf
  obtain ⟨t,ht⟩ := h (S.image v)
  refine ⟨π t,fun x hx => ?_⟩
  have he := congrArg π (ht (v x) (Finset.mem_image_of_mem v hx))
  rwa [map_mul,map_mul,hr,hs,hv] at he

theorem descend_adds {π : G →* P} (hπ : Function.Surjective π)
    {a : G × G →* G} {b : P × P →* P}
    (h : ∀ x y, π (a (x,y)) = b (π x,π y)) (ha : Adds a) : Adds b := by
  constructor
  · refine local_surjection π π hπ ?_ (fun _ => rfl) ha.left
    intro x
    change π (a (x,1)) = b (π x,1)
    rw [h,map_one]
  · refine local_surjection π π hπ ?_ (fun _ => rfl) ha.right
    intro x
    change π (a (1,x)) = b (1,π x)
    rw [h,map_one]
  have hs : Function.Surjective (π.prodMap π) := by
    rintro ⟨x,y⟩
    obtain ⟨m,rfl⟩ := hπ x
    obtain ⟨n,rfl⟩ := hπ y
    exact ⟨(m,n),rfl⟩
  refine local_surjection π (π.prodMap π) hs ?_ ?_ ha.middle
  · rintro ⟨x,y⟩
    change π (a (a (x,y),a (x,y))) = b (b (π x,π y),b (π x,π y))
    rw [h,h]
  · rintro ⟨x,y⟩
    change π (a (a (x,x),a (y,y))) = b (b (π x,π x),b (π y,π y))
    rw [h,h,h]

#print axioms local_surjection
#print axioms descend_adds

end WeightProof.Socket
