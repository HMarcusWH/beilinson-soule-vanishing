import HornRoutes

/-!
The signed maximal minors of m + 1 vectors give a dependence over the prime ring.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Cofactor

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


def minor (x : Fin (m+1) → Fin m → F) (i : Fin (m+1)) : F :=
  (Matrix.of fun j => x (i.succAbove j)).det

def term (x : Fin (m+1) → Fin m → F) (i : Fin (m+1)) : Fin m → F :=
  ((-1:F)^i.val * minor x i) • x i

theorem vanish (x : Fin (m+1) → Fin m → F) : ∑ i, term x i = 0 := by
  ext j
  let A : Matrix (Fin (m+1)) (Fin (m+1)) F :=
    .of fun i => Fin.cons (α := fun _ => F) (x i j) (x i)
  have he : A.det = 0 :=
    det_zero_of_column_eq (Fin.succ_ne_zero j) (fun i => by simp [A])
  rw [det_succ_column_zero] at he
  rw [Finset.sum_apply]
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  have em : (A.submatrix i.succAbove Fin.succ).det = minor x i := by
    unfold minor
    congr 1
  rw [em]
  simp [A,term,mul_right_comm]

theorem replace_minor (x : Fin (m+1) → Fin m → F) (i : Fin (m+1))
    (v : Fin m → F) : minor (Function.update x i v) i = minor x i := by
  unfold minor
  congr 1
  ext j k
  simp [Fin.succAbove_ne]

theorem head (v : Fin m → F) :
    term (Fin.cons (α := fun _ => Fin m → F) v (fun j => Pi.single j 1)) 0 = v := by
  let x := Fin.cons (α := fun _ => Fin m → F) v (fun j => Pi.single j 1)
  have hm : minor x 0 = 1 := by
    have e : (Matrix.of fun j => x ((0 : Fin (m+1)).succAbove j)) = 1 := by
      ext i j
      simp [x,Pi.single_apply,Matrix.one_apply,eq_comm]
    unfold minor
    rw [e,det_one]
  change ((-1:F)^((0 : Fin (m+1)).val) * minor x 0) • x 0 = v
  rw [hm]
  simp [x]

#print axioms vanish
#print axioms replace_minor
#print axioms head

end WeightProof.Cofactor
