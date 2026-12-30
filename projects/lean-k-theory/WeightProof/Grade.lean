module

public import WeightProof.Shear

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Modular


/-!
A degree filtration on a free module, with no bound on its length in
the statement. Cutting one value at a time changes the action by a
locally finite shear.
-/

open Matrix

variable {G R : Type} [Group G] [CommRing R] {n : ℕ}

def Upper (v : Fin n → ℕ) (f : G →* SquareGL R n) : Prop :=
  ∀ x i j, v j < v i → (f x).val i j = 0

def trunc (v : Fin n → ℕ) (k : ℕ) (A : Mat R n) : Mat R n :=
  Matrix.of (fun i j => if min (v i) k = min (v j) k then A i j else 0)

variable {v : Fin n → ℕ} {f : G →* SquareGL R n}

theorem trunc_mul (hf : Upper v f) (k : ℕ) (x y : G) :
    trunc v k (f (x*y)).val = trunc v k (f x).val * trunc v k (f y).val := by
  ext i j
  rw [map_mul,Units.val_mul]
  simp only [trunc,of_apply,mul_apply]
  have e : (if min (v i) k = min (v j) k then ∑ l, (f x).val i l * (f y).val l j else 0) =
      ∑ l, if min (v i) k = min (v j) k then (f x).val i l * (f y).val l j else 0 := by
    by_cases he : min (v i) k = min (v j) k <;> simp [he]
  rw [e]
  apply Finset.sum_congr rfl
  intro l _
  by_cases a : v l < v i
  · simp [hf x i l a]
  by_cases b : v j < v l
  · simp [hf y l j b]
  split_ifs <;> first | rfl | omega | simp

def cut (hf : Upper v f) (k : ℕ) : G →* SquareGL R n :=
  MonoidHom.toHomUnits (M := Mat R n)
    { toFun := fun x => trunc v k (f x).val
      map_one' := by
        ext i j
        by_cases h : i = j <;> simp [h,trunc,one_apply]
      map_mul' := trunc_mul hf k }

theorem cut_apply (hf : Upper v f) (k : ℕ) (x : G) (i j : Fin n) :
    (cut hf k x).val i j =
      if min (v i) k = min (v j) k then (f x).val i j else 0 := rfl

theorem cut_zero (hf : Upper v f) : cut hf 0 = f := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  ext i j
  simp [cut_apply]

def layer (R : Type) [CommRing R] (v : Fin n → ℕ) (k : ℕ) : Mat R n :=
  diagonal (fun i => if v i = k then 1 else 0)

theorem layer_comm (hf : Upper v f) (k : ℕ) (x : G) :
    layer R v k * (cut hf (k+1) x).val = (cut hf (k+1) x).val * layer R v k := by
  ext i j
  rw [layer,diagonal_mul,mul_diagonal,cut_apply]
  split_ifs <;> first | omega | simp

theorem layer_off (hf : Upper v f) (k : ℕ) (x : G) :
    Off (layer R v k) ((cut hf k x).val - (cut hf (k+1) x).val) := by
  constructor
  · ext i j
    rw [layer,diagonal_mul,Matrix.sub_apply,cut_apply,cut_apply]
    by_cases h : v j < v i
    · simp [hf _ _ _ h]
    split_ifs <;> first | omega | simp
  · ext i j
    rw [layer,mul_diagonal,Matrix.sub_apply,cut_apply,cut_apply,Matrix.zero_apply]
    by_cases h : v j < v i
    · simp [hf _ _ _ h]
    split_ifs <;> first | omega | simp

theorem cut_homology (p : ℕ) [NeZero p] [Module (ZMod p) R]
    (hf : Upper v f) (d k : ℕ) :
    fwd d (cut hf k) = fwd d f := by
  induction k with
  | zero => rw [cut_zero]
  | succ k ih =>
    exact (shear_homology p (layer R v k) (cut hf (k+1)) (cut hf k)
      (layer_comm hf k) (layer_off hf k) d).trans ih

def gradedRep (hf : Upper v f) := cut hf (Finset.univ.sup v)

theorem gradedRep_apply (hf : Upper v f) (x : G) (i j : Fin n) :
    (gradedRep hf x).val i j = if v i = v j then (f x).val i j else 0 := by
  rw [gradedRep,cut_apply,min_eq_left (Finset.le_sup (f:=v) (Finset.mem_univ i)),
    min_eq_left (Finset.le_sup (f:=v) (Finset.mem_univ j))]

theorem graded_homology (p : ℕ) [NeZero p] [CharP R p]
    (hf : Upper v f) (d : ℕ) :
    fwd d (gradedRep hf) = fwd d f := by
  let _ : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  exact cut_homology p hf d _

end WeightProof.Modular
