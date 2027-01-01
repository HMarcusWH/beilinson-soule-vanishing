import GridCone

/-!
Comparison to the product complex. Define the map by coning the image
of the differential to the first vertex. This makes naturality for
arbitrary maps of the two vertex sets a direct induction.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

def front : ℕ → Chain (G × H) →ₗ[ℚ] Box G H
  | 0 => Finsupp.linearCombination ℚ fun s =>
    ε (one s) • cell (tip s.head.1) (tip s.head.2)
  | d+1 => Finsupp.linearCombination ℚ fun s =>
    raise s.head.1 s.head.2 (front d (raw (one s)))

theorem front_zero (s : Slat (G × H)) :
    front 0 (one s) = ε (one s) • cell (tip s.head.1) (tip s.head.2) := by
  rw [front,one,Finsupp.linearCombination_single,one_smul]
  rfl

theorem front_succ (d : ℕ) (s : Slat (G × H)) :
    front (d+1) (one s) = raise s.head.1 s.head.2 (front d (raw (one s))) := by
  rw [front,one,Finsupp.linearCombination_single,one_smul]
  rfl

theorem front_total {x : Chain (G × H)} (hx : x ∈ Degree _ d) : front d x ∈ Total G H d := by
  induction d generalizing x with
  | zero =>
    refine by_support _ hx fun s _ => ?_
    rw [front_zero]
    exact (Total ..).smul_mem _ (cell_total rfl)
  | succ d ih =>
    refine by_support _ hx fun s (hs : s.len = d+1) => ?_
    rw [front_succ]
    have hm : one s ∈ Degree _ (d+1) := Finsupp.single_mem_supported _ _ hs
    exact raise_total _ _ (ih (raw_degree hm))

theorem aug_front (d : ℕ) (x : Chain (G × H)) :
    augBox (front d x) = if d = 0 then ε x else 0 := by
  cases d with
  | zero =>
    rw [expand x]
    simp only [map_sum,map_smul,front_zero,aug_cell,ε_one,aug,Int.cast_one,
      smul_eq_mul,mul_one,ite_true]
  | succ d =>
    rw [expand x]
    simp only [map_sum,map_smul,front_succ,aug_raise,smul_zero,Finset.sum_const_zero,
      Nat.succ_ne_zero,ite_false]

theorem front_raw {x : Chain (G × H)} (hx : x ∈ Degree _ d) :
    differential (front d x) = front (d-1) (raw x) := by
  induction d generalizing x with
  | zero => rw [differential_zero (front_total hx),raw_zero hx,map_zero]
  | succ d ih =>
    rw [expand x]
    simp only [map_sum,map_smul,Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hm : one s ∈ Degree _ (d+1) :=
      Finsupp.single_mem_supported _ _ ((Finsupp.mem_supported _ _).mp hx hs)
    have h := contract s.head.1 s.head.2 (front d (raw (one s)))
    rw [ih (raw_degree hm),raw_raw,map_zero,map_zero,add_zero,aug_front,aug_raw,
      ite_self,zero_smul,sub_zero] at h
    rw [front_succ,h]

theorem front_send (f : G → I) (g : H → J) (d : ℕ) (x : Chain (G × H)) :
    front d (send (Prod.map f g) x) = along f g (front d x) := by
  induction d generalizing x with
  | zero =>
    rw [expand x]
    simp only [map_sum,map_smul,send_one,front_zero,head_map,Prod.map_fst,Prod.map_snd,
      along_cell,Slat.map,ε_one,aug_map]
  | succ d ih =>
    rw [expand x]
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [send_one,front_succ,front_succ,head_map,← send_one,raw_send,ih,raise_along]
    rfl

variable [Group G] [Group H]

theorem front_N (d : ℕ) (x : Chain (G × H)) :
    normalize (front d (N x)) = normalize (front d x) := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : N (one s) = send (Prod.map (· * s.head.1⁻¹) (· * s.head.2⁻¹)) (one s) := by
    rw [N_one,core,tag,send_one]
    rfl
  rw [h,front_send,normalize_along]

def image (d : ℕ) : Chain (G × H) →ₗ[ℚ] Box G H := normalize.comp (front d)

theorem image_total {x : Chain (G × H)} (hx : x ∈ Degree _ d) :
    image d x ∈ Total G H d := normalize_total (front_total hx)

theorem image_bd {x : Chain (G × H)} (hx : x ∈ Degree _ d) :
    boundary (image d x) = image (d-1) (bd x) := by
  rw [image,image,LinearMap.comp_apply,LinearMap.comp_apply,boundary_normalize,
    front_raw hx,bd_eq,front_N]

theorem image_push [Group I] [Group J] (f : G →* I) (g : H →* J)
    (d : ℕ) (x : Chain (G × H)) :
    image d (push (f.prodMap g) x) = boxMap (push f) (push g) (image d x) := by
  change normalize (front d (send (Prod.map (⇑f) (⇑g)) x)) = _
  rw [front_send]
  exact normalize_nat f g _

#print axioms front_zero
#print axioms front_succ
#print axioms front_total
#print axioms aug_front
#print axioms front_raw
#print axioms front_send
#print axioms front_N
#print axioms image_total
#print axioms image_bd
#print axioms image_push

end WeightProof.Grid
