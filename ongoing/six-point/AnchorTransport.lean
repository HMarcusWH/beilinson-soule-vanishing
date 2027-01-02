import AnchorCarrier

/-!
Moving from relative coinvariants to the homology of an explicit subgroup.
The retraction of the underlying free right K-set need only be equivariant
under K. The difference with the original map is a prism on raw chains.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.Modular

variable {G H : Type} [Group G] [Group H] {d : ℕ} {U K : Subgroup H} {x : Chain H}

def ComesFrom (K : Subgroup H) (d : ℕ) (x : Chain H) (m : ℕ) : Prop :=
  ∃ z ∈ Cycle K d, x - push K.subtype z ∈ Boundary H d ∧ z.support.card ≤ m

theorem transport_retraction (K : Subgroup H) :
    ∃ r : H → K, ∀ h : H, ∀ g : K, r (h*g.val) = r h * g := by
  let C (x : H) := {y : H | x⁻¹*y ∈ K}
  have fixed (x : H) (g : K) : C (x*g.val) = C x := by
    ext y
    change (x*g.val)⁻¹*y ∈ K ↔ x⁻¹*y ∈ K
    rw [mul_inv_rev,mul_assoc]
    constructor
    · intro h
      simpa only [mul_inv_cancel_left] using K.mul_mem g.prop h
    exact fun h => K.mul_mem (K.inv_mem g.prop) h
  have ne (x) : (C x).Nonempty := ⟨x,show x⁻¹*x ∈ K by rw [inv_mul_cancel];exact K.one_mem⟩
  let pick (S : Set H) := if h : S.Nonempty then h.choose else 1
  have hp (x) : pick (C x) ∈ C x := by
    rw [show pick (C x) = (ne x).choose from dite_eq_left (ne x)]
    exact (ne x).choose_spec
  let r (x) : K := ⟨(pick (C x))⁻¹*x,by
    have h : x⁻¹ * pick (C x) ∈ K := hp x
    simpa [mul_inv_rev] using K.inv_mem h⟩
  refine ⟨r,fun x g => Subtype.ext ?_⟩
  change (pick (C (x*g.val)))⁻¹ * (x*g.val) = (pick (C x))⁻¹*x*g.val
  rw [fixed,mul_assoc]

theorem annihilate {V : Type} [Group V] (f : Chain H →ₗ[ℚ] Chain V)
    (h : ∀ a ∈ K, ∀ y, f (shift a y) = f y) (hx : x ∈ rel (K : Set H)) : f x = 0 := by
  suffices hh : rel (K : Set H) ≤ LinearMap.ker f from hh hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,ha,y,rfl⟩
  change f (shift a y - y) = 0
  rw [map_sub,h a ha,sub_self]

theorem from_subgroup (hx : x ∈ Degree H d) (hr : raw x ∈ rel (K : Set H)) :
    ComesFrom K d (N x) x.support.card := by
  obtain ⟨r,he⟩ := transport_retraction K
  let f : H → H := K.subtype ∘ r
  let z := N (send r x)
  have hz : z ∈ Cycle K d := by
    refine ⟨N_graded (send_degree _ hx),?_⟩
    change bd (N (send r x)) = 0
    rw [bd_N,bd_eq,raw_send]
    refine annihilate (N.comp (send r)) ?_ hr
    intro a ha y
    have hf : r ∘ (· * a) = (· * (⟨a,ha⟩ : K)) ∘ r := funext (fun x => he _ ⟨a,ha⟩)
    simp only [LinearMap.comp_apply,shift,send_send,hf]
    rw [← send_send,N_send]
  have proj : N (prism f id (raw x)) = 0 := by
    refine annihilate (N.comp (prism f id)) ?_ hr
    intro a ha y
    have ht (x) : f (x * a) = f x * a := congrArg Subtype.val (he x ⟨a,ha⟩)
    rw [LinearMap.comp_apply,shift,prism_natural f id (· * a) (· * a) ht (fun _ => rfl),N_send]
    rfl
  refine ⟨z,hz,⟨N (prism f id x),N_graded (prism_mem _ _ hx),?_⟩,
    (map_bound core _).trans (map_bound (Slat.map r) _)⟩
  rw [bd_N,bd_eq,prism_boundary,send_id,map_sub,map_sub,proj,sub_zero]
  have hh : N (send f x) = push K.subtype z := by
    unfold f z
    rw [← send_send]
    exact N_push _ _
  rw [hh]

theorem obstruction_in_subgroup {m : ℕ} (h : ComesFrom K d x m) (hn : x ∉ Boundary H d) :
    ∃ z ∈ Cycle K d, z ∉ Boundary K d ∧ push K.subtype z ∉ Boundary H d ∧
      x - push K.subtype z ∈ Boundary H d ∧ z.support.card ≤ m := by
  obtain ⟨z,hz,he,hc⟩ := h
  have hp : push K.subtype z ∉ Boundary H d := by
    intro h'
    have hh := (Boundary H d).add_mem he h'
    rw [sub_add_cancel] at hh
    exact hn hh
  refine ⟨z,hz,?_,hp,he,hc⟩
  rintro ⟨b,hb,rfl⟩
  exact hp ⟨_,push_graded K.subtype hb,bd_push ..⟩

#print axioms transport_retraction
#print axioms annihilate
#print axioms from_subgroup
#print axioms obstruction_in_subgroup

end WeightProof.Anchor
