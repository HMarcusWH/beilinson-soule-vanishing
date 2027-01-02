import AnchorTransport
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
A coherent choice of rational paths is a group section of the endpoint
map. Freeness gives a section by lifting the individual generators.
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

variable {G H : Type} [Group G] [Group H] {d : ℕ} {φ : G →* H}

def vertex (a : H) : Chain H := one (tip a)

theorem vertex_shift (a g : H) : shift g (vertex a) = vertex (a*g) := send_one _ _

structure Arc (H : Type) [Group H] where
  dest : H
  path : Chain H
  degree : path ∈ Degree H 1
  bound : raw path = vertex dest - vertex 1

private theorem arc_ext {a b : Arc H} (he : a.dest = b.dest) (hp : a.path = b.path) : a = b := by
  cases a
  cases b
  congr

instance : One (Arc H) := ⟨⟨1,0,(Degree H 1).zero_mem,by rw [map_zero,sub_self]⟩⟩

instance : Mul (Arc H) := ⟨fun a b =>
  ⟨a.dest*b.dest,shift b.dest a.path + b.path,
    (Degree H 1).add_mem (send_degree _ a.degree) b.degree,by
      have hh : raw (shift b.dest a.path) = shift b.dest (raw a.path) := raw_send _ _
      rw [map_add,hh,a.bound,b.bound,map_sub,vertex_shift,vertex_shift,one_mul,sub_add_sub_cancel]⟩⟩

instance : Inv (Arc H) := ⟨fun a =>
  ⟨a.dest⁻¹,-shift a.dest⁻¹ a.path,(Degree H 1).neg_mem (send_degree _ a.degree),by
    have hh : raw (shift a.dest⁻¹ a.path) = shift a.dest⁻¹ (raw a.path) := raw_send _ _
    rw [map_neg,hh,a.bound,map_sub,vertex_shift,vertex_shift,one_mul,mul_inv_cancel,neg_sub]⟩⟩

instance : Group (Arc H) where
  mul_assoc a b c := by
    refine arc_ext (mul_assoc a.dest b.dest c.dest) ?_
    change shift c.dest (shift b.dest a.path + b.path) + c.path =
      shift (b.dest*c.dest) a.path + (shift c.dest b.path + c.path)
    rw [shift_mul,map_add,add_assoc]
  one_mul a := by
    refine arc_ext (one_mul a.dest) ?_
    change shift a.dest 0 + a.path = a.path
    rw [map_zero,zero_add]
  mul_one a := by
    refine arc_ext (mul_one a.dest) ?_
    change shift 1 a.path + 0 = a.path
    rw [shift_one,add_zero]
  inv_mul_cancel a := by
    refine arc_ext (inv_mul_cancel a.dest) ?_
    change shift a.dest (-shift a.dest⁻¹ a.path) + a.path = 0
    rw [map_neg,← shift_mul,inv_mul_cancel,shift_one,neg_add_cancel]

def endpoint (H : Type) [Group H] : Arc H →* H where
  toFun := Arc.dest
  map_mul' _ _ := rfl
  map_one' := rfl

def segment (a : H) : Arc H where
  dest := a
  path := cone 1 (vertex a)
  degree := cone_degree 1 (show vertex a ∈ Degree H 0 from Finsupp.single_mem_supported _ _ rfl)
  bound := by
    have hm : vertex a ∈ Degree H 0 := Finsupp.single_mem_supported _ _ rfl
    rw [raw_cone,raw_zero hm,map_zero,sub_zero]
    simp [vertex,ε_one,aug]

structure PathsOver (φ : G →* H) where
  arcs : G →* Arc H
  projects : (endpoint H).comp arcs = φ

def free_paths [IsFreeGroup G] (φ : G →* H) : PathsOver φ where
  arcs := IsFreeGroup.lift fun a => segment (φ (IsFreeGroup.of a))
  projects := by
    apply IsFreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply,IsFreeGroup.lift_of]
    rfl

theorem path_endpoint (p : PathsOver φ) (a : G) : (p.arcs a).dest = φ a :=
  DFunLike.congr_fun p.projects a

theorem cocycle (p : PathsOver φ) (a b : G) :
    (p.arcs (a*b)).path = shift (φ b) (p.arcs a).path + (p.arcs b).path := by
  rw [map_mul,← path_endpoint p b]
  rfl

#print axioms vertex_shift
#print axioms path_endpoint
#print axioms cocycle

end WeightProof.Anchor
