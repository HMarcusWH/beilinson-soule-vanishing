import ShearOperator
import PolarWeight

/-!
Two ways to produce a primitive in a column of the frame calculation.
At a single mark use restriction. At two or more marks use the sign
of an exchange whose action on stabilizer homology is trivial.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open WeightProof.Shear

abbrev Form (G : Type) := Chain G →ₗ[ℚ] ℚ

def Closed (d : ℕ) (f : Form G) := ∀ x ∈ Degree G (d+1), f (raw x) = 0

def Fixed (K : Subgroup G) (f : Form G) := ∀ a ∈ K, ∀ x, f (shift a x) = f x

def Kills (K : Subgroup G) (d : ℕ) (f : Form G) :=
  ∀ x ∈ Degree G d, raw x ∈ rel (K : Set G) → f x = 0

variable {K : Subgroup G} {f : Form G}

theorem fixed_rel (h : Fixed K f) {x : Chain G} (hx : x ∈ rel (K : Set G)) : f x = 0 := by
  suffices hh : rel (K : Set G) ≤ LinearMap.ker f from hh hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,ha,y,rfl⟩
  change f (shift a y - y) = 0
  rw [map_sub,h a ha,sub_self]

theorem primitive_of_kills (hk : Kills K d f) :
    ∃ g : Form G, Fixed K g ∧ ∀ x ∈ Degree G d, g (raw x) = f x := by
  let R := rel (K : Set G)
  let S : Set (Chain G × ℚ) := {u | ∃ x ∈ Degree G d, u.1 - raw x ∈ R ∧ f x = u.2}
  have hz : (0 : Chain G × ℚ) ∈ S :=
    ⟨0,(Degree G d).zero_mem,by simp [R],map_zero f⟩
  have add : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S := by
    rintro u ⟨x,hx,he,hf⟩ v ⟨y,hy,he',hf'⟩
    refine ⟨x+y,(Degree G d).add_mem hx hy,?_,by rw [map_add,hf,hf'];rfl⟩
    rw [Prod.fst_add,map_add,add_sub_add_comm]
    exact R.add_mem he he'
  have graph : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2 = v.2 := by
    rintro u ⟨x,hx,he,hf⟩ v ⟨y,hy,he',hf'⟩ heq
    have hr := R.sub_mem he' he
    rw [heq,sub_sub_sub_cancel_left] at hr
    rw [← hf,← hf',← sub_eq_zero,← map_sub]
    exact hk _ ((Degree G d).sub_mem hx hy) (by rwa [map_sub])
  obtain ⟨g,hg⟩ := graph_extension S ⟨0,hz⟩ add graph
  refine ⟨g,?_,fun x hx => hg (raw x,f x) ⟨x,hx,by simp,rfl⟩⟩
  intro a ha x
  rw [← sub_eq_zero,← map_sub]
  exact hg (shift a x - x,0) ⟨0,(Degree G d).zero_mem,
    by rw [map_zero,sub_zero];exact difference (show a ∈ (K : Set G) from ha) _,map_zero f⟩

theorem kills_swap {t : G} {σ : K →* K} (ha : Acts t σ)
    (hs : fwd d σ = LinearMap.id) (hc : Closed d f) (hi : Fixed K f)
    (ht : ∀ x, f (shift t x) = -f x) : Kills K d f := by
  intro x hx hr
  obtain ⟨r,he⟩ := transport_retraction K
  have hz := projected_cycle hx hr r he
  let z : Cycle K d := ⟨_,hz⟩
  have hh : push σ z.val - z.val ∈ Boundary K d := by
    change (pushCycle d σ z - z).val ∈ Boundary K d
    rw [← cl_zero,map_sub,← fwd_cl,hs,LinearMap.id_apply,sub_self]
  have hw := (Boundary _ _).add_mem (translated ha hx hr r he) hh
  change N (send r (shift t x)) - push σ z.val + (push σ z.val - z.val) ∈ _ at hw
  rw [sub_add_sub_cancel] at hw
  have hm : raw (shift t x - x) ∈ rel (K : Set G) := by
    rw [map_sub,shift,raw_send]
    refine (rel _).sub_mem (send_rel (K := K) (shift t) ?_ hr) hr
    intro a h
    refine ⟨t⁻¹*a*t,preserves ha _ h,fun y => ?_⟩
    rw [← shift_mul,← shift_mul,← mul_assoc t,mul_inv_cancel_left]
  obtain ⟨y,hy,ey⟩ := projected_fill ((Degree _ _).sub_mem (send_degree _ hx) hx)
    hm r he (by rw [map_sub,map_sub];exact hw)
  have he' := fixed_rel hi ey
  change f (shift t x - x - raw y) = 0 at he'
  rw [map_sub,map_sub,hc _ hy,ht] at he'
  linarith

#print axioms fixed_rel
#print axioms primitive_of_kills
#print axioms kills_swap

end WeightProof.Frame
