import GridDifferential

/-!
Contract the first direction, then the second at the selected vertex of
the first. The same formula works on raw chains over arbitrary sets.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

def augBox : Box G H →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun a => (a.1.aug : ℚ) * (a.2.aug : ℚ)

def pin (a : G) : Chain G →ₗ[ℚ] Chain G := ε.smulRight (one (tip a))

def raise (a : G) (b : H) : Box G H →ₗ[ℚ] Box G H :=
  boxMap (cone a) LinearMap.id + boxMap (pin a) (cone b)

theorem pin_apply (a : G) (x : Chain G) : pin a x = ε x • one (tip a) := rfl

theorem aug_cell (s : Slat G) (t : Slat H) : augBox (cell s t) = ε (one s) * ε (one t) := by
  rw [augBox,cell,Finsupp.linearCombination_single,one_smul,ε_one,ε_one]

theorem aug_rect (x : Chain G) (y : Chain H) : augBox (rect x y) = ε x * ε y := by
  rw [expand x,expand y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,rect_one,aug_cell,
    Finset.sum_mul,Finset.mul_sum,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem aug_diff (z : Box G H) : augBox (differential z) = 0 := by
  rw [split_box z]
  simp only [map_sum,map_smul,← rect_one,differential_rect,map_add,aug_rect,aug_raw,
    zero_mul,mul_zero,zero_add,smul_zero,Finset.sum_const_zero]

theorem raise_rect (a : G) (b : H) (x : Chain G) (y : Chain H) :
    raise a b (rect x y) = rect (cone a x) y + rect (pin a x) (cone b y) := by
  rw [raise,LinearMap.add_apply,box_rect,box_rect,LinearMap.id_apply]

theorem aug_raise (a : G) (b : H) (z : Box G H) : augBox (raise a b z) = 0 := by
  rw [split_box z]
  simp only [map_sum,map_smul,← rect_one,raise_rect,map_add,aug_rect,ε_cone,zero_mul,mul_zero,
    zero_add,smul_zero,Finset.sum_const_zero]

theorem pin_natural (f : G → I) (a : G) (x : Chain G) :
    send f (pin a x) = pin (f a) (send f x) := by
  rw [pin_apply,pin_apply,map_smul,aug_send,send_one,Slat.map]

theorem raise_along (f : G → I) (g : H → J) (a : G) (b : H) (z : Box G H) :
    along f g (raise a b z) = raise (f a) (g b) (along f g z) := by
  rw [split_box z]
  simp only [map_sum,map_smul,along,← rect_one,raise_rect,map_add,box_rect,pin_natural,send_cone]

theorem pin_degree (a : G) {x : Chain G} (hx : x ∈ Degree G d) :
    pin a x ∈ Degree G d := by
  rw [pin_apply]
  by_cases h : d = 0
  · subst d
    exact (Degree G _).smul_mem _ (one_mem (tip a))
  rw [eps_zero (by omega) hx,zero_smul]
  exact zero_mem _

theorem raise_total (a : G) (b : H) {z : Box G H} (hz : z ∈ Total G H d) :
    raise a b z ∈ Total G H (d+1) := by
  refine by_total _ hz fun s t h => ?_
  rw [← rect_one,raise_rect]
  apply (Total _ _ _).add_mem
  · rw [show d+1 = s.len+1+t.len by omega]
    exact rect_total (cone_degree _ (one_mem _)) (one_mem _)
  rw [show d+1 = s.len+(t.len+1) by omega]
  exact rect_total (pin_degree _ (one_mem _)) (cone_degree _ (one_mem _))

private theorem contract_rect (a : G) (b : H) (x : Chain G) (y : Chain H) :
    differential (raise a b (rect x y)) + raise a b (differential (rect x y)) =
    rect x y - augBox (rect x y) • cell (tip a) (tip b) := by
  have hh : parity (pin a x) = pin a x := by
    rw [pin_apply,map_smul,parity_apply (one_mem _),len,pow_zero,one_smul]
  have h0 : raw (pin a x) = 0 := by
    rw [pin_apply,map_smul,raw_zero (one_mem (tip a)),smul_zero]
  have h1 : pin a (parity x) = pin a x := by rw [pin_apply,parity_aug,pin_apply]
  rw [raise_rect,map_add,differential_rect,differential_rect,differential_rect,
    map_add,raise_rect,raise_rect,parity_cone,h0,hh,h1,raw_cone,raw_cone,aug_rect]
  simp only [pin_apply,aug_raw,zero_smul,map_sub,map_neg,map_zero,map_smul,
    LinearMap.sub_apply,LinearMap.zero_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    rect_one,smul_smul]
  rw [mul_comm (ε y)]
  abel

theorem contract (a : G) (b : H) (z : Box G H) :
    differential (raise a b z) + raise a b (differential z) =
    z - augBox z • cell (tip a) (tip b) := by
  rw [split_box z]
  simp only [map_sum,map_smul,Finset.sum_smul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    ← smul_add,smul_assoc,← smul_sub]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← rect_one,contract_rect]

#print axioms pin_apply
#print axioms aug_cell
#print axioms aug_rect
#print axioms aug_diff
#print axioms raise_rect
#print axioms aug_raise
#print axioms pin_natural
#print axioms raise_along
#print axioms pin_degree
#print axioms raise_total
#print axioms contract

end WeightProof.Grid
