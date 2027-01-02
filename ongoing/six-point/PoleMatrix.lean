import PoleEntry

/-!
Multiplicative matrix symbols and elementary lifts.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]


def Mark (A : Matrix ι ι (Kt F)) (w : Board F ι) :=
  ∀ i j, Rep (A i j) (entry w i j)

def Made (A : Matrix ι ι (Kt F)) := ∃ w : (Board F ι)ˣ, Mark A w.val

variable {A B : Matrix ι ι (Kt F)} {u v : Board F ι}

omit [Fintype ι] in
theorem mark_one : Mark (1 : Matrix ι ι (Kt F)) (1 : Board F ι) := by
  intro i j
  rw [entry_one,one_apply]
  split
  · exact rep_one
  · exact rep_zero

omit [Fintype ι] in
theorem mark_add (hu : Mark A u) (hv : Mark B v) : Mark (A+B) (u+v) := by
  intro i j
  rw [entry_add,Matrix.add_apply]
  exact rep_add (hu i j) (hv i j)

theorem mark_mul (hu : Mark A u) (hv : Mark B v) : Mark (A*B) (u*v) := by
  intro i j
  rw [entry_mul,mul_apply]
  exact rep_sum _ fun k _ => rep_mul (hu i k) (hv k j)

theorem mark_diff (hu : Mark A u) (hv : Mark A v) : Tiny (u-v) := by
  apply tiny_entries
  intro i j
  rw [show entry (u-v) i j = entry u i j - entry v i j from rfl]
  exact rep_diff (hu i j) (hv i j)

theorem made_mul (hu : Made A) (hv : Made B) : Made (A*B) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  exact ⟨x*y,mark_mul hx hy⟩

def off (i j : ι) (f : Oper F) : Board F ι :=
  (ins F i).comp (f.comp (pr F j))

omit [Fintype ι] in
theorem off_apply (i j : ι) (f : Oper F) (x : Vec F ι) (k : ι) :
    off i j f x k = if k=i then f (x j) else 0 := ins_apply _ _ _

omit [Fintype ι] in
theorem off_sq {i j : ι} (h : i ≠ j) (f : Oper F) : off i j f * off i j f = 0 := by
  apply LinearMap.ext
  intro x
  funext k
  simp [Module.End.mul_apply,off_apply,h.symm]

omit [Fintype ι] in
theorem off_mark (i j : ι) {x : Kt F} {f : Oper F} (h : Rep x f) :
    Mark (single i j x) (off i j f) := by
  intro a b
  rw [single_apply]
  split
  next he =>
    obtain ⟨rfl,rfl⟩ := he
    have hg : entry (off i j f) i j = f := by
      apply LinearMap.ext
      intro p
      simp [entry_apply,off_apply,ins_apply]
    rwa [hg]
  next he =>
    have hg : entry (off i j f) a b = 0 := by
      apply LinearMap.ext
      intro p
      by_cases ha : i=a
      · have hb : j ≠ b := fun h' => he ⟨ha,h'⟩
        subst a
        simp [entry_apply,off_apply,ins_apply,hb]
      · simp [entry_apply,off_apply,Ne.symm ha]
    rw [hg]
    exact rep_zero

omit [Fintype ι] in
theorem made_trans {i j : ι} (h : i ≠ j) (x : Kt F) :
    Made (transvection i j x) := by
  obtain ⟨f,hf⟩ := lift_exists x
  let t := off i j f
  have ht : t*t=0 := off_sq h f
  exact ⟨⟨1+t,1-t,by rw [add_mul,one_mul,mul_sub,mul_one,ht,sub_zero,sub_add_cancel],
    by rw [sub_mul,one_mul,mul_add,mul_one,ht,add_zero,add_sub_cancel_right]⟩,
      mark_add mark_one (off_mark i j hf)⟩

#print axioms mark_one
#print axioms mark_add
#print axioms mark_mul
#print axioms mark_diff
#print axioms made_mul
#print axioms off_apply
#print axioms off_sq
#print axioms off_mark
#print axioms made_trans

end WeightProof.Pole
