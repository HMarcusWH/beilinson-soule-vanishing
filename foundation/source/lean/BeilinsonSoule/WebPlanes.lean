module

public import BeilinsonSoule.WebJets

/-!
The linear part of the five-plane calculation. Test exterior equality
by contraction with dual vectors. Once the three lines in U₁ + U₂ have
been chosen, two dual coordinates give the remaining common vector Z.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Web

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

def cut (f : V →ₗ[F] F) (x y : V) := f x • y - f y • x

theorem canonical (f : V →ₗ[F] F) (X A Y B Z : V) :
    cut f X A - cut f Y B - cut f (X-Y) (Z-Y) + cut f (A-B) (Z-B)
      + cut f (X-Y-(A-B)) (Z-Y-A) = 0 := by
  simp only [cut, map_sub, sub_smul, smul_sub]
  abel

theorem reduce (f : V →ₗ[F] F) (X A Y B P Q R : V)
    (h : cut f X A - cut f Y B - cut f (X-Y) P + cut f (A-B) Q
      + cut f (X-Y-(A-B)) R = 0) :
    cut f (X-Y) (P-R-A) = cut f (A-B) (Q-R-Y) := by
  apply sub_eq_zero.mp
  calc
    _ = -(cut f X A - cut f Y B - cut f (X-Y) P + cut f (A-B) Q
        + cut f (X-Y-(A-B)) R) := by
      simp only [cut, map_sub, sub_smul, smul_sub]
      abel
    _ = 0 := by rw [h, neg_zero]

/-- Equality of two decomposable alternating tensors with independent
first factors gives three slopes for the second factors. -/
theorem adjust (f g : V →ₗ[F] F) (p q u v : V)
    (fp : f p = 1) (fq : f q = 0) (gp : g p = 0) (gq : g q = 1)
    (hf : cut f p u = cut f q v) (hg : cut g p u = cut g q v) :
    ∃ s t w : F, u = s • p + t • q ∧ v = (-t) • p + w • q := by
  simp only [cut, fp, fq, gp, gq, one_smul, zero_smul, zero_sub] at hf hg
  have hu : u = f u • p + (-f v) • q := by
    rw [neg_smul, ← sub_eq_add_neg]
    calc
      _ = (u - f u • p) + f u • p := (sub_add_cancel ..).symm
      _ = _ := by rw [hf]; abel
  have hv : v = (-g u) • p + g v • q := by
    rw [neg_smul]
    exact (eq_sub_iff_add_eq.mp hg).symm
  have ht : g u = -f v := by
    calc
      _ = g (f u • p + (-f v) • q) := congrArg g hu
      _ = _ := by simp [gp, gq]
  exact ⟨f u, g u, g v, by rw [ht]; exact hu, hv⟩

/-- The basis correction, with the change in each individual plane
a multiple of its own line. -/
theorem normal (f g : V →ₗ[F] F) (X A Y B P Q R : V)
    (fp : f (X-Y) = 1) (fq : f (A-B) = 0)
    (gp : g (X-Y) = 0) (gq : g (A-B) = 1)
    (h : ∀ l : V →ₗ[F] F,
      cut l X A - cut l Y B - cut l (X-Y) P + cut l (A-B) Q
      + cut l (X-Y-(A-B)) R = 0) :
    ∃ (Z : V) (a b c : F), P = Z - Y + a • (X-Y) ∧
      Q = Z - B + b • (A-B) ∧ R = Z - Y - A + c • (X-Y-(A-B)) := by
  obtain ⟨s,t,w,hu,hv⟩ := adjust f g (X-Y) (A-B) (P-R-A) (Q-R-Y) fp fq gp gq
    (reduce f X A Y B P Q R (h f)) (reduce g X A Y B P Q R (h g))
  refine ⟨R - t • (X-Y-(A-B)) + Y + A, s+t, w-1-t, t, ?_, ?_, ?_⟩
  · calc
      P = (P - R - A) + A + R := by abel
      _ = _ := by rw [hu, add_smul, smul_sub t (X-Y) (A-B)]; abel
  · calc
      Q = (Q - R - Y) + Y + R := by abel
      _ = _ := by
        rw [hv, neg_smul, sub_smul, sub_smul, one_smul, smul_sub t (X-Y) (A-B)]
        abel
  · abel

end BeilinsonSoule.Web
