import TorusSubgroup
import AnchorDying

/-!
Stable image of the diagonal subgroup in full homology. Sums allow
different conjugating elements and padding ranks for each contribution.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable

namespace WeightProof.Torus

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

variable {z : Chain (SquareGL F r)} {u : r ≤ n}

def atStage (F : Type) [Field F] (d r : ℕ) : Submodule ℚ (Chain (SquareGL F r)) :=
  Boundary _ d ⊔ (Cycle (axis F r) d).map (push (axis F r).subtype)

theorem atStage_pad (u : r ≤ n) (hz : z ∈ atStage F d r) :
    push (SquareGL.pad F u) z ∈ atStage F d n := by
  obtain ⟨x,hx,y,⟨t,ht,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add,push_push,← axis_square_commutes,← push_push]
  exact Submodule.mem_sup.mpr ⟨_,push_boundary _ hx,_,⟨_,push_cycle _ ht,rfl⟩,rfl⟩

theorem atStage_boundary : Boundary (SquareGL F r) d ≤ atStage F d r := le_sup_left

def toral (F : Type) [Field F] (d r : ℕ) : Submodule ℚ (Chain (SquareGL F r)) where
  carrier := {t | ∃ (s : ℕ) (h : r ≤ s), push (SquareGL.pad F h) t ∈ atStage F d s}
  zero_mem' := ⟨r,le_rfl,by rw [map_zero];exact (atStage _ _ _).zero_mem⟩
  add_mem' := by
    rintro x y ⟨p,hp,ex⟩ ⟨q,hq,ey⟩
    have hx := atStage_pad (le_max_left p q) ex
    have hy := atStage_pad (le_max_right p q) ey
    rw [push_push,SquareGL.pad_comp_pad] at hx hy
    refine ⟨max p q,hp.trans (le_max_left p q),?_⟩
    rw [map_add]
    exact (atStage _ _ _).add_mem hx hy
  smul_mem' := by
    rintro c x ⟨p,hp,ex⟩
    exact ⟨p,hp,by rw [map_smul];exact (atStage _ _ _).smul_mem _ ex⟩

theorem boundary_toral : Boundary (SquareGL F r) d ≤ toral F d r :=
  fun _ h => ⟨r,le_rfl,atStage_pad _ (atStage_boundary h)⟩

theorem atStage_toral (h : z ∈ atStage F d r) : z ∈ toral F d r :=
  ⟨r,le_rfl,atStage_pad _ h⟩

theorem dying_toral : Anchor.dying F d r ≤ toral F d r := by
  rintro x ⟨s,h,he⟩
  exact ⟨s,h,atStage_boundary he⟩

theorem toral_reflect (h : push (SquareGL.pad F u) z ∈ toral F d n) :
    z ∈ toral F d r := by
  obtain ⟨p,hp,ex⟩ := h
  rw [push_push,SquareGL.pad_comp_pad] at ex
  exact ⟨p,u.trans hp,ex⟩

theorem toral_forward (u : r ≤ n) (h : z ∈ toral F d r) :
    push (SquareGL.pad F u) z ∈ toral F d n := by
  obtain ⟨s,hs,ex⟩ := h
  have hx := atStage_pad (le_max_left s n) ex
  rw [push_push,SquareGL.pad_comp_pad] at hx
  refine ⟨max s n,le_max_right s n,?_⟩
  rwa [push_push,SquareGL.pad_comp_pad]

theorem atStage_iff (hz : z ∈ Cycle _ d) :
    z ∈ atStage F d r ↔ ∃ a : Hom (axis F r) d,
      cl d ⟨z,hz⟩ = fwd d (axis F r).subtype a := by
  constructor
  · intro hm
    obtain ⟨x,hx,y,⟨t,ht,rfl⟩,he⟩ := Submodule.mem_sup.mp hm
    refine ⟨cl d ⟨t,ht⟩,?_⟩
    rw [fwd_cl,← sub_eq_zero,← map_sub,cl_zero]
    change z - push (axis F r).subtype t ∈ _
    rw [← he,add_sub_cancel_right]
    exact hx
  · rintro ⟨a,ha⟩
    obtain ⟨t,rfl⟩ := cl_surj d a
    rw [fwd_cl,← sub_eq_zero,← map_sub,cl_zero] at ha
    exact Submodule.mem_sup.mpr ⟨z - push (axis F r).subtype t.val,ha,_,
      ⟨t.val,t.property,rfl⟩,sub_add_cancel _ _⟩

#print axioms atStage_pad
#print axioms atStage_boundary
#print axioms boundary_toral
#print axioms atStage_toral
#print axioms dying_toral
#print axioms toral_reflect
#print axioms toral_forward
#print axioms atStage_iff

end WeightProof.Torus
