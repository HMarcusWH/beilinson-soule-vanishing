import RayCircuits

/-!
The reduced diagonal of an arbitrary representation image and its comparison with positive bidegrees of the source.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.TwoTerm

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton

def movePairs (f : G →* Single F n) (d : ℕ) :=
  (pairAt n).comp (fwd d (f.prodMap f))

theorem reduced_induced (f : G →* Single F n) (x : Hom G d) :
    reduced F d (induced f x) = movePairs f d (delta G d x) := by
  rw [induced,LinearMap.comp_apply,reduced_apply,delta_fwd]
  rfl

theorem pairs_cross (f : G →* Single F n) (e : p+q=d) (x : Hom G p) (y : Hom G q) :
    movePairs f d (cross e x y) = both F e (induced f x) (induced f y) := by
  rw [movePairs,LinearMap.comp_apply,cross_fwd,induced,induced,LinearMap.comp_apply,
    LinearMap.comp_apply,both_apply]

theorem reduced_vanish (hd : 0 < d) (f : G →* Single F n)
    (h : ∀ p q (e : p+q=d), 0 < p → 0 < q → ∀ u v,
      both F e (induced f u) (induced f v) = 0)
    (x : Hom G d) : reduced F d (induced f x) = 0 := by
  rw [reduced_induced]
  refine mixed_span (MonoidHom.id G) (MonoidHom.id G) hd
    (LinearMap.ker (movePairs f d)) ?_ x
  intro p q e hp hq u v
  rw [LinearMap.mem_ker,pairs_cross]
  exact h _ _ e hp hq _ _

theorem recovered (hd : 0 < d) (x : Space F d) (he : reduced F d x = 0) :
    includePrim F d (project F d x) = x := by
  obtain ⟨y,rfl⟩ := (reduced_iff _).mp he
  rw [project_primitive hd]

theorem induced_one (f : G →* Single F n) (x : Hom G 1) :
    induced f x = includePrim F 1 (symbol f x) :=
  (recovered (by decide) _ (reduced_vanish (by decide) f
    (fun p q e hp hq _ _ => by omega) x)).symm

theorem induced_two {f : G →* Single F n} (hf : ∀ x : Hom G 1, induced f x = 0)
    (x : Hom G 2) : induced f x = includePrim F 2 (symbol f x) := by
  refine (recovered (by decide) _ (reduced_vanish (by decide) f ?_ x)).symm
  intro p q e hp hq u v
  obtain rfl : p = 1 := by omega
  rw [hf,map_zero,LinearMap.zero_apply]

#print axioms reduced_induced
#print axioms pairs_cross
#print axioms reduced_vanish
#print axioms recovered
#print axioms induced_one
#print axioms induced_two

end WeightProof.TwoTerm
