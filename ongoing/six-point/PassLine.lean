import PassUnit
import PassQuotient

/-!
A loop in the quotient and a commuting family. Compute the boundary before projection.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pass

variable {G P H J : Type} [Group G] [Group P] [Group H] [Group J]
    {π : G →* P} {d p q : ℕ}


variable {h g u c : Box G P} {b : Box P P}


variable {D : Copies π} {i j n : ℕ} {A : Set (Box G P)}

variable {ℓ : Hom π.ker d →ₗ[ℚ] ℚ}
variable {f : Form G} {w : Form P}

open WeightProof.Grid


def edge (a : J) : Chain J := one (add 1 (tip a))

theorem edge_mem (a : J) : edge a ∈ Degree J 1 := one_mem_degree rfl

theorem raw_edge (a : J) : raw (edge a) = one (tip a) - one (tip 1) := by
  rw [edge,← cone_one,raw_cone,raw_zero (one_mem_degree rfl),map_zero,sub_zero,
    ε_one,aug,Int.cast_one,one_smul]

theorem edge_cycle (a : J) : edge a ∈ Cycle J 1 := by
  refine ⟨Finsupp.single_mem_supported _ _ ?_,?_⟩
  · exact ⟨rfl,rfl⟩
  change bd (edge a) = 0
  rw [bd_eq,raw_edge,map_sub,N_one,N_one]
  simp [core,tag,Slat.map,head]

def loop (a : J) : Hom J 1 := cl 1 ⟨_,edge_cycle a⟩

def slab (A : J → G) (r : H →* G) (d : ℕ) (y : Chain J) : Chain H →ₗ[ℚ] Chain G :=
  (send (fun v : J × H => A v.1 * r v.2)).comp ((back d).comp (rect y))

omit [Group J] in
theorem slab_eq (A : J → G) (r : H →* G) (d : ℕ) (y : Chain J) (x : Chain H) :
    slab A r d y x = send (fun v : J × H => A v.1 * r v.2) (back d (rect y x)) := rfl

omit [Group J] in
theorem slab_tip (A : J → G) (r : H →* G) (d : ℕ) (a : J) (x : Chain H) :
    slab A r d (one (tip a)) x = send (fun v => A a * r v) (alone d x) := by
  have he := alone_along (fun _ : Unit => a) (id : H → H) d (one (tip ())) x
  rw [send_one,Slat.map,send_id] at he
  rw [slab_eq,← he,alone_eq,send_send,send_send]
  rfl

omit [Group J] in
theorem slab_global (hf : Global f) (A : J → G) (r : H →* G) (d : ℕ) (y : Chain J) :
    Global (f.comp (slab A r d y)) := by
  intro t x
  have ht := alone_along (id : J → J) (· * t) d y x
  rw [send_id] at ht
  rw [LinearMap.comp_apply,LinearMap.comp_apply,slab_eq,slab_eq,shift,← ht,send_send]
  have hw := hf (r t) (send (fun v : J × H => A v.1 * r v.2) (back d (rect y x)))
  rw [shift,send_send] at hw
  refine Eq.trans ?_ hw
  congr 3
  funext v
  simp [map_mul,mul_assoc]

omit [Group H] in
theorem slab_total (e : 1+d=p+1) (a : J) {x : Chain H} (hx : x ∈ Degree H d) :
    rect (edge a) x ∈ Total J H (p+1) := e ▸ rect_total (edge_mem a) hx

theorem slab_boundary (hf : Global f) (A : J → G) (r : H →* G)
    (a : J) (x : Cycle H d) :
    f (raw (slab A r (d+1) (edge a) x.val)) =
    f (send (fun v => A a * r v) (alone d x.val)) -
      f (send (fun v => A 1 * r v) (alone d x.val)) := by
  have hw := global_N (slab_global hf A r d (edge a)) (raw x.val)
  rw [← bd_eq,show bd x.val = 0 from x.prop.2,map_zero,LinearMap.comp_apply] at hw
  have ht := slab_total (show 1+d=d+1 by omega) a (graded_le x.prop.1)
  rw [slab_eq,raw_send,back_differential ht,Nat.add_sub_cancel,differential_rect,raw_edge,
    parity_apply (edge_mem _),pow_one,neg_smul,one_smul,map_neg,LinearMap.neg_apply,
    ← sub_eq_add_neg]
  simp only [map_sub,LinearMap.sub_apply]
  rw [← slab_eq,← slab_eq,← slab_eq,slab_tip,slab_tip,← hw,sub_zero]

#print axioms edge_mem
#print axioms raw_edge
#print axioms edge_cycle
#print axioms slab_eq
#print axioms slab_tip
#print axioms slab_global
#print axioms slab_total
#print axioms slab_boundary

end WeightProof.Pass
