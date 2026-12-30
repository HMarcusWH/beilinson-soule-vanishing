module

public import Research.GridIsolate

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

open Finset Submodule

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
variable (e : G → V)

theorem neg_error (he : e 0 = 0) (x : G) : -e x - e (-x) ∈ Quad e := by
  simpa [he] using second e x (-x)

theorem signed_box (he : e 0 = 0) (i u j v : I) (x : G) :
    box i u j v (e x) ∈ Reach e := by
  have H : box i u j v (e x) - law e (box i u j v x) ∈ Reach e := by
    apply all_quad e he
    intro a b
    have H := neg_error e he x
    by_cases h : i=a <;> by_cases k : u=a <;>
      by_cases l : j=b <;> by_cases m : v=b <;>
      simp [box,atom,law,h,k,l,m,he] <;> exact H
  exact ((Reach e).sub_mem_iff_left (point e (bal_box i u j v x))).mp H

theorem box_linear (he : e 0 = 0) (i u j v : I) {w : V} (h : w ∈ Mass e) :
    box i u j v w ∈ Reach e := by
  unfold Mass at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact signed_box e he i u j v a
  | zero =>
    have H : box i u j v (0:V) = 0 := by
      funext a b
      simp [box,atom]
    rw [H]
    exact (Reach e).zero_mem
  | add x y _ _ hx hy =>
    have H : ∀ i j, atom i j (x+y) = atom i j x + atom i j y := by
      intro i j
      funext a b
      simp only [atom, Pi.add_apply]
      split <;> simp
    rw [show box i u j v (x+y) = box i u j v x + box i u j v y by
      unfold box
      simp only [H]
      abel]
    exact (Reach e).add_mem hx hy
  | smul r x _ hx =>
    have H : ∀ i j, atom i j (r • x) = r • atom i j x := by
      intro i j
      funext a b
      simp only [atom, Pi.smul_apply]
      split <;> simp
    rw [show box i u j v (r • x) = r • box i u j v x by
      simp only [box,H,smul_sub,smul_add]]
    exact (Reach e).smul_mem r hx

def clean (A : Table V) : Table V :=
  ∑ i, ∑ j, box i 2 j 2 (A i j)

omit [Module ℚ V] in
theorem bal_clean (A : Table V) : Bal (clean A) :=
  bal_sum _ _ fun _ _ => bal_sum _ _ fun _ _ => bal_box _ _ _ _ _

theorem clean_mem (he : e 0 = 0) {A : Table V} (ha : ∀ i j, A i j ∈ Mass e) :
    clean A ∈ Reach e :=
  (Reach e).sum_mem fun i _ => (Reach e).sum_mem fun j _ =>
    box_linear e he _ _ _ _ (ha i j)

omit [Module ℚ V] in
theorem clean_corner (A : Table V) {i j : I} (hi : i ≠ 2) (hj : j ≠ 2) :
    clean A i j = A i j := by
  simp only [clean,sum_apply,box,Pi.add_apply,Pi.sub_apply,atom,
    Ne.symm hi,Ne.symm hj,false_and,and_false,ite_false,sub_zero,add_zero,ite_and]
  simp

end BeilinsonSoule.Grids
