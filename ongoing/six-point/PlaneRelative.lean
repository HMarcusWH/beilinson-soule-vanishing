import RayTransport
import GridInverse

/-!
Test a stabilizer-invariant closed form after removing a subgroup that does not change the homology image.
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

variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}
  {K U : Subgroup G} {x : Chain G} {a b : V} {u : G}

variable {D T : Subgroup G} {τ : G →* G} {c : V}

def Carries (K D : Subgroup G) (d : ℕ) :=
  ∃ h : D ≤ K, Function.Surjective (fwd d (Subgroup.inclusion h))

theorem cycles_relative (U : Subgroup G) {z : Chain U} (hz : z ∈ Cycle U d) :
    raw (push U.subtype z) ∈ rel (U : Set G) := by
  have hh := normal_difference U (raw z)
  rw [← bd_eq,show bd z = 0 from hz.2,map_zero,zero_sub] at hh
  rw [raw_push]
  exact (Submodule.neg_mem_iff _).mp hh

theorem fixed_bd (hf : Fixed K f) (hc : Closed d f) {z : Chain K}
    (hz : z ∈ Boundary K d) : f (push K.subtype z) = 0 := by
  obtain ⟨y,hy,rfl⟩ := hz
  rw [bd_eq]
  have hh := fixed_rel hf (normal_difference K (raw y))
  rw [map_sub,sub_eq_zero] at hh
  rw [hh,← raw_push]
  exact hc _ (send_degree _ (graded_le hy))

theorem fixed_cycles (hf : Fixed K f) (hc : Closed d f)
    (ht : ∀ z ∈ Cycle K d, f (push K.subtype z) = 0) : Kills K d f := by
  intro x hx hr
  obtain ⟨r,he⟩ := transport_retraction K
  let R (u : G) := (r u).val
  have hh := agrees_relative hf hc R (fun a ha u =>
    congrArg Subtype.val (he u ⟨a,ha⟩)) hx hr
  have hn := fixed_rel hf (normal_difference K (send r x))
  rw [map_sub,ht _ (projected_cycle hx hr r he),zero_sub,neg_eq_zero] at hn
  have hR : send R x = push K.subtype (send r x) := (send_send K.subtype r x).symm
  rwa [← hh,hR]

theorem carries_kills (hm : Carries K D d) (hf : Fixed K f) (hc : Closed d f)
    (ht : Kills D d f) : Kills K d f := by
  obtain ⟨h,hh⟩ := hm
  refine fixed_cycles hf hc ?_
  intro z hz
  obtain ⟨y,hy⟩ := hh (cl d ⟨z,hz⟩)
  obtain ⟨u,rfl⟩ := cl_surj d y
  let t := Subgroup.inclusion h
  have hb : (push t u.val - z) ∈ Boundary K d := by
    change (pushCycle d t u - (⟨z,hz⟩ : Cycle K d)).val ∈ _
    rw [← cl_zero,map_sub,← fwd_cl,sub_eq_zero]
    exact hy
  have he := fixed_bd hf hc hb
  rw [map_sub,map_sub,push_push,sub_eq_zero] at he
  rw [← he]
  exact ht _ (send_degree _ (graded_le u.property.1)) (cycles_relative D u.property)

theorem carries_end (h : D ≤ K) (φ : K →* K) (hm : ∀ a, (φ a).val ∈ D)
    (he : fwd d φ = LinearMap.id) : Carries K D d := by
  let t : K →* D := (K.subtype.comp φ).codRestrict D hm
  refine ⟨h,fun y => ⟨fwd d t y,?_⟩⟩
  rw [fwd_fwd]
  change fwd d φ y = y
  rw [he];rfl

theorem inverse_kills (hcomm : ∀ a b : D, a*b = b*a)
    (hi : ∀ a ∈ D, τ a = a⁻¹) (hf : Fixed D f) (hc : Closed 3 f)
    (he : ∀ x ∈ Degree G 3, raw x ∈ rel (D : Set G) → f (push τ x) = f x) :
    Kills D 3 f := by
  let : CommGroup D := { (inferInstance : Group D) with mul_comm := hcomm }
  refine fixed_cycles hf hc ?_
  intro z hz
  have hx := he (push D.subtype z) (send_degree _ (graded_le hz.1)) (cycles_relative D hz)
  have ht : τ.comp D.subtype = D.subtype.comp (Grid.invert D) :=
    MonoidHom.ext fun a => hi _ a.prop
  rw [push_push,ht,← push_push] at hx
  have hh := fixed_bd hf hc (Grid.invert_sign D 3 z hz)
  rw [map_sub,map_smul,map_sub,map_smul,hx,smul_eq_mul] at hh
  linarith

#print axioms cycles_relative
#print axioms fixed_bd
#print axioms fixed_cycles
#print axioms carries_kills
#print axioms carries_end
#print axioms inverse_kills

end WeightProof.Frame
