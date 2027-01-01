import PolarSpectrum

/-! A primitive summand on stable homology and additivity on
arbitrary cycles. No primitive preimage is assumed. -/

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

theorem primitive_exists (F : Type) [Field F] (hd : 0 < d) :
    ∃ P : Space F d →ₗ[ℚ] K F d, ∀ x, includePrim F d (P x) = first F d x := by
  choose p hp using fun x : Space F d => (reduced_iff _).mp (first_reduced hd x)
  refine ⟨⟨⟨p,?_⟩,?_⟩,hp⟩
  · intro x y
    apply prim_injective
    rw [map_add,hp,hp,hp,map_add]
  · intro c x
    apply prim_injective
    change includePrim F d (p (c • x)) = includePrim F d (c • p x)
    rw [map_smul,hp,hp,map_smul]

def project (F : Type) [Field F] (d : ℕ) : Space F d →ₗ[ℚ] K F d :=
  if hd : 0 < d then (primitive_exists F hd).choose else 0

theorem project_spec (hd : 0 < d) (x : Space F d) :
    includePrim F d (project F d x) = first F d x := by
  rw [project,dite_eq_left hd]
  exact (primitive_exists F hd).choose_spec x

theorem project_primitive (hd : 0 < d) (x : K F d) :
    project F d (includePrim F d x) = x := by
  apply prim_injective
  rw [project_spec hd,first_primitive]

theorem project_kill (hd : 0 < d) {x : Space F d} (hx : x ∈ band (double F d) 2 d) :
    project F d x = 0 := by
  apply prim_injective
  rw [project_spec hd,first_zero hx,map_zero]

theorem project_merge (e : p+q=d) (hp : 0 < p) (hq : 0 < q)
    (x : Space F p) (y : Space F q) :
    project F d (merge F d (both F e x y)) = 0 :=
  project_kill (by omega) (band_map (merge F d) double_merge (both_band e hp hq x y))

def symbol (f : G →* Single F n) : Hom G d →ₗ[ℚ] K F d :=
  (project F d).comp (induced f)

theorem symbol_apply (f : G →* Single F n) (x : Hom G d) :
    symbol f x = project F d (put n (fwd d f x)) := rfl

theorem symbol_primitive (hd : 0 < d) (f : G →* Single F n) (x : Prim G d) :
    symbol f x.val = Integral.value f x := by
  have hh := project_primitive hd (ι n (pfwd d f x))
  rw [prim_apply] at hh
  exact hh

theorem symbol_perm {f : G →* Single F n} {g : G →* Single F m} (h : Permuted f g) :
    symbol (d := d) f = symbol g := by rw [symbol,symbol,perm_induced h]

theorem symbol_pad (u : n ≤ m) (f : G →* Single F n) :
    symbol (d := d) ((SquareGL.pad F u).comp f) = symbol f := by
  rw [symbol,symbol,induced_pad]

theorem symbol_comp (f : H →* Single F n) (g : G →* H) (x : Hom G d) :
    symbol f (fwd d g x) = symbol (f.comp g) x := by
  rw [symbol,LinearMap.comp_apply,induced_comp]
  rfl

theorem join_equal_size (hd : 0 < d) (f g : G →* Single F n) (x : Hom G d) :
    symbol (join f g) x = symbol f x + symbol g x := by
  let L : PairStage F d n →ₗ[ℚ] K F d := (project F d).comp ((merge F d).comp (pairAt n))
  have hs : ∀ p q (e : p+q=d), 0 < p → 0 < q →
      ∀ (u : Level F p n) (v : Level F q n), cross e u v ∈ LinearMap.ker L := by
    intro p q e hp hq u v
    have hh := project_merge e hp hq (put n u) (put n v)
    rw [both_apply] at hh
    exact hh
  have ht := mixed_span f g hd (LinearMap.ker L) hs x
  rw [LinearMap.mem_ker,map_sub,map_sub] at ht
  simp only [L,LinearMap.comp_apply,merge_induced,induced_left,induced_right] at ht
  rw [← sub_eq_zero,← sub_sub]
  exact ht

theorem symbol_join (hd : 0 < d) (f : G →* Single F n) (g : G →* Single F m) (x : Hom G d) :
    symbol (join f g) x = symbol f x + symbol g x := by
  have hh := join_equal_size hd ((SquareGL.pad F (le_max_left n m)).comp f)
    ((SquareGL.pad F (le_max_right n m)).comp g) x
  rwa [symbol_perm (join_pad ..),symbol_pad,symbol_pad,symbol_pad] at hh

#print axioms primitive_exists
#print axioms project_spec
#print axioms project_primitive
#print axioms project_kill
#print axioms project_merge
#print axioms symbol_apply
#print axioms symbol_primitive
#print axioms symbol_perm
#print axioms symbol_pad
#print axioms symbol_comp
#print axioms join_equal_size
#print axioms symbol_join

end WeightProof.Polar
