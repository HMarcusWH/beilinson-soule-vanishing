module

public import Research.BridgeMerge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Relations


variable {S G J A B : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]
variable (p : S → G) (R : S → A →+ B)
variable (rho : G → A →+ A)

def product : List S → G
  | [] => 1
  | x :: w => p x * product w

def Fox : List S → A →+ B
  | [] => 0
  | x :: w => (R x).comp (rho (product p w)) + Fox w

theorem product_join (u v : List S) : product p (u++v) = product p u * product p v := by
  induction u with
  | nil => simp [product]
  | cons x u ih => simp only [List.cons_append,product,ih,mul_assoc]

variable (mul_rho : ∀ a b t, rho (a*b) t=rho a (rho b t))
include mul_rho in
theorem fox_join (u v : List S) (t : A) :
    Fox p R rho (u++v) t=Fox p R rho u (rho (product p v) t)+Fox p R rho v t := by
  induction u with
  | nil => simp [Fox]
  | cons x u ih =>
    simp only [List.cons_append,Fox,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
      product_join,mul_rho,ih,add_assoc]

variable (one_rho : ∀ t, rho 1 t=t)
include mul_rho one_rho in
theorem fox_repeat (u v : List S) (t : A) (hv : product p v=1) :
    Fox p R rho (u++v) t=Fox p R rho u t+Fox p R rho v t := by
  rw [fox_join p R rho mul_rho,hv,one_rho]

include mul_rho one_rho in
theorem fox_rotate (u v : List S) (t : A) (h : product p (u++v)=1) :
    Fox p R rho (v++u) (rho (product p v) t) = Fox p R rho (u++v) t := by
  rw [fox_join p R rho mul_rho,fox_join p R rho mul_rho,← mul_rho,
    ← product_join,h,one_rho,add_comm]

include mul_rho one_rho in
theorem fox_translate (u r v : List S) (t : A)
    (hr : product p r=1) (cancel : Fox p R rho (u++v) t=0) :
    Fox p R rho (u++r++v) t=Fox p R rho r (rho (product p v) t) := by
  rw [fox_join p R rho mul_rho,fox_repeat p R rho mul_rho one_rho _ _ _ hr]
  rw [fox_join p R rho mul_rho] at cancel
  rw [add_right_comm,cancel,zero_add]

/- At each occurrence of j take the action of the prefix on the left. -/
variable (k : J → G)

def emit (k : J → G) (rho : G → A →+ A) (j : J) [DecidableEq J] :
    List J → A → A
  | [], _ => 0
  | i::u, t => (if i=j then t else 0)+rho (k i) (emit k rho j u t)

include mul_rho one_rho in
theorem prefix_sum [DecidableEq J] [Fintype J] (w : List J) (t : A) :
    (∑ j, emit k rho j w (t-rho (k j) t))=t-rho (product k w) t := by
  induction w with
  | nil => simp [emit,product,one_rho]
  | cons x u ih =>
    simp only [emit,Finset.sum_add_distrib,← map_sum,ih,product,mul_rho,map_sub]
    simp

include mul_rho one_rho in
theorem prefix_action [DecidableEq J] [Fintype J] (w : List J) (t : A) (D : A →+ B) :
    (∑ j, D (emit k rho j w (t-rho (k j) t)))=D t-D (rho (product k w) t) := by
  rw [← map_sum,prefix_sum rho mul_rho one_rho k w t,map_sub]

end BeilinsonSoule.Relations
