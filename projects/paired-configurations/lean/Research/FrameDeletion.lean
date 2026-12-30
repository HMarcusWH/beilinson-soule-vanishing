module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
Rotation of one slot to the front, with the sign retained. This is the
one-slot version of the face computation for an alternating tuple complex.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.FrameDeletion

variable {n : ℕ} {S I W : Type} [Fintype I] [AddCommGroup W] [Module ℚ W]

def cut (j : Fin (n+1)) (v : Fin (n+1) → S) := v ∘ j.succAbove

def rotate (j : Fin (n+1)) (v : Fin (n+1) → S) := v ∘ j.cycleRange.symm

theorem first (j : Fin (n+1)) (v : Fin (n+1) → S) :
    rotate j v 0 = v j := by simp [rotate]

theorem rest (j : Fin (n+1)) (v : Fin (n+1) → S) :
    cut 0 (rotate j v) = cut j v := by
  ext i
  simp [cut,rotate]

theorem orientation (j : Fin (n+1)) :
    Equiv.Perm.sign j.cycleRange.symm = (-1:ℤˣ)^j.val := by
  rw [← Equiv.Perm.inv_def,Equiv.Perm.sign_inv,Fin.sign_cycleRange]

def side (w : I → ℚ) (a : I → Fin (n+1) → S)
    (F : (Fin n → S) → W) (j : Fin (n+1)) := ∑ i, w i • F (cut j (a i))

theorem same (w : I → ℚ) (a : I → Fin (n+1) → S)
    (F : (Fin n → S) → W) (j : Fin (n+1))
    (e : I ≃ I) (orient : ∀ i, w (e i) = (-1:ℚ)^j.val*w i)
    (equiv : ∀ i, F (cut 0 (a (e i))) = F (cut 0 (rotate j (a i)))) :
    (-1:ℚ)^j.val • side w a F j = side w a F 0 := by
  rw [side,Finset.smul_sum,side,← Equiv.sum_comp e (fun i => w i • F (cut 0 (a i)))]
  exact Finset.sum_congr rfl fun i _ => by rw [orient,equiv,rest,mul_smul]

theorem balanced (w : I → ℚ) (a : I → Fin (n+1) → S)
    (F : (Fin n → S) → W)
    (transport : ∀ j : Fin (n+1), (-1:ℚ)^j.val • side w a F j = side w a F 0)
    (cycle : ∑ j : Fin (n+1), (-1:ℚ)^j.val • side w a F j = 0)
    (j : Fin (n+1)) : side w a F j = 0 := by
  have he : ((n:ℚ)+1) • side w a F 0 = 0 := by
    simp_rw [transport] at cycle
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℚ,Nat.cast_add,Nat.cast_one] using cycle
  have hf : side w a F 0 = 0 := (smul_eq_zero.mp he).resolve_left (by positivity)
  have hg := (transport j).trans hf
  exact (smul_eq_zero.mp hg).resolve_left (pow_ne_zero _ (by norm_num))

theorem paired (w : I → ℚ) (a : I → Fin (n+1) → S) (b : Fin (n+1) → S)
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (F : (Fin n → S × S) → V)
    (j : Fin (n+1)) (h : side w a (fun u => F fun k => (u k,cut j b k)) j = 0) :
    side w (fun i k => (a i k,b k)) F j = 0 := h

omit [AddCommGroup W] [Module ℚ W] in
theorem pair_test {G : Type} [Group G] [MulAction G S] (b : Fin n → S)
    (F : (Fin n → S × S) → W)
    (inv : ∀ (g : G) (x : Fin n → S × S), F (fun i => (g • (x i).1,(x i).2)) = F x)
    (g : G) (a : Fin n → S) :
    F (fun i => (g • a i,b i)) = F (fun i => (a i,b i)) := inv g (fun i => (a i,b i))

theorem cancel_constant (w : I → ℚ) (h : ∑ i, w i = 0) (v : W) :
    ∑ i, w i • v = 0 := by rw [← Finset.sum_smul,h,zero_smul]

theorem cancel_on_mark {X : Type} [DecidableEq X] (w : I → ℚ) (f : I → X)
    (h : ∀ x, ∑ i, (if f i = x then w i else 0) = 0) (b : X → W) :
    ∑ i, w i • b (f i) = 0 := by
  let S := Finset.univ.image f
  calc
    _ = ∑ i, ∑ x ∈ S, (if f i = x then w i else 0) • b x := by
      apply Finset.sum_congr rfl
      intro i hi
      have hm : f i ∈ S := Finset.mem_image_of_mem f hi
      simp [ite_smul, hm]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro x _
      rw [← Finset.sum_smul,h,zero_smul]

end BeilinsonSoule.FrameDeletion
