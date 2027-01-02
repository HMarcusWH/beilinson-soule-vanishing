import PolarCross

/-! The kernel of the stable reduced diagonal is the primitive limit. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

open Grid

def delta (G : Type) [Group G] (d : ℕ) : Hom G d →ₗ[ℚ] Hom (G × G) d :=
  fwd d (diag G) - fwd d (MonoidHom.inl G G) - fwd d (MonoidHom.inr G G)

theorem delta_fwd (f : G →* H) (x : Hom G d) :
    delta H d (fwd d f x) = fwd d (f.prodMap f) (delta G d x) := by
  simp only [delta,LinearMap.sub_apply,map_sub,fwd_fwd]
  have hl : (f.prodMap f).comp (MonoidHom.inl G G) = (MonoidHom.inl H H).comp f :=
    MonoidHom.ext fun a => by simp
  have hr : (f.prodMap f).comp (MonoidHom.inr G G) = (MonoidHom.inr H H).comp f :=
    MonoidHom.ext fun a => by simp
  rw [hl,hr]
  rfl

def reduced (F : Type) [Field F] (d : ℕ) : Space F d →ₗ[ℚ] Pairs F d :=
  liftFull (fun n => (pairAt n).comp (delta _ d)) (by
    intro n m u x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,delta_fwd]
    exact pair_pad u _)

theorem reduced_apply (x : Level F d n) :
    reduced F d (put n x) = pairAt n (delta _ d x) := by
  rw [reduced,liftFull_apply]
  rfl

theorem reduced_zero (x : K F d) : reduced F d (includePrim F d x) = 0 := by
  obtain ⟨n,_,x,rfl⟩ := Stable.cover 0 x
  have hh : delta _ d x.val = 0 := x.property
  rw [prim_apply,reduced_apply,hh,map_zero]

theorem reduced_iff (x : Space F d) :
    reduced F d x = 0 ↔ ∃ z, includePrim F d z = x := by
  refine ⟨?_,by rintro ⟨z,rfl⟩;exact reduced_zero z⟩
  obtain ⟨n,x,rfl⟩ := full_cover x
  rw [reduced_apply,pair_ker]
  rintro ⟨m,h,he⟩
  rw [padPair,← delta_fwd] at he
  refine ⟨ι m ⟨_,he⟩,?_⟩
  rw [prim_apply]
  exact full_pad h x

theorem reduced_into (hd : 0 < d) (W : Submodule ℚ (Pairs F d))
    (h : ∀ p q (e : p+q=d), 0 < p → 0 < q →
      ∀ (u : Space F p) (v : Space F q), both F e u v ∈ W)
    (x : Space F d) : reduced F d x ∈ W := by
  obtain ⟨n,x,rfl⟩ := full_cover x
  rw [reduced_apply]
  refine mixed_span (MonoidHom.id _) (MonoidHom.id _) hd (W.comap (pairAt n)) ?_ x
  intro p q e hp hq a b
  have hh := h p q e hp hq (put n a) (put n b)
  rw [both_apply] at hh
  exact hh

#print axioms delta_fwd
#print axioms reduced_apply
#print axioms reduced_zero
#print axioms reduced_iff
#print axioms reduced_into

end WeightProof.Polar
