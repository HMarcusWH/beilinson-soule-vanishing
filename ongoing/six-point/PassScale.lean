import PassBand

/-!
Each correction fixes the eigenvalue two and eliminates one mixed eigenvalue.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pass

variable {G P H J : Type} [Group G] [Group P] [Group H] [Group J]
    {π : G →* P} {d p q : ℕ}


variable {h g u c : Box G P} {b : Box P P}


variable {D : Copies π} {i j n : ℕ} {A : Set (Box G P)}


def trim (D : Copies π) (i : ℕ) (h : Box G P) : Box G P :=
  ((2:ℚ) - 2^i)⁻¹ • (((h.comp (push D.down)).flip.comp (push D.up)).flip - (2:ℚ)^i • h)

theorem trim_apply (D : Copies π) (i : ℕ) (h : Box G P) (y : Chain P) (x : Chain G) :
    trim D i h y x =
      ((2:ℚ) - 2^i)⁻¹ • (h (push D.down y) (push D.up x) - (2:ℚ)^i • h y x) := rfl

theorem trim_equiv (D : Copies π) (i : ℕ) (he : EquivBox π h) :
    EquivBox π (trim D i h) := by
  intro a y x
  rw [trim_apply,trim_apply,push_shift,push_shift,← D.square,he,he]

theorem trim_face (D : Copies π) (i : ℕ) (h : Box G P) :
    trim D i (h.comp raw) = (trim D i h).comp raw := by
  refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
  rw [trim_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,trim_apply,raw_push]

theorem trim_integrate (D : Copies π) (i : ℕ)
    (hi : ∀ y ∈ Degree P p, ∀ x ∈ Degree G q, u y (raw x) = h y x) :
    ∀ y ∈ Degree P p, ∀ x ∈ Degree G q, trim D i u y (raw x) = trim D i h y x := by
  intro y hy x hx
  rw [trim_apply,trim_apply,← raw_push,hi y hy x hx,
    hi (push D.down y) (send_degree _ hy) (push D.up x) (send_degree _ hx)]

theorem trim_pair (D : Copies π) (hs : Function.Surjective π) (hq : Quiet π)
    (he : EquivBox π h) (hv : VClosed p q h) (hh : HClosed p q h)
    {y : Chain P} (hy : Eigen D.down p i y) {z : Chain π.ker} (hz : Eigen D.fibre q j z)
    (n : ℕ) : trim D n h y (push π.ker.subtype z) =
       ((2:ℚ) - 2^n)⁻¹ • (((2:ℚ)^(i+j) - 2^n) • h y (push π.ker.subtype z)) := by
  have ha := on_left hs hq he hv hh (push_cycle D.fibre hz.1) _ hy.2
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero] at ha
  have hb := on_right he hv hy.1 _ hz.2
  rw [map_sub,map_smul,map_sub,map_smul,sub_eq_zero] at hb
  have eq : push D.up (push π.ker.subtype z) = push π.ker.subtype (push D.fibre z) := by
    rw [push_push,push_push]
    exact congrArg (fun f => push f z) (MonoidHom.ext D.restrict)
  rw [trim_apply,eq,ha,hb,smul_smul,pow_add,sub_smul]

structure Prepared (π : G →* P) (D : Copies π) (p q : ℕ) (A : Set (Box G P)) : Prop where
  start : A.Nonempty
  act : ∀ h ∈ A, EquivBox π h
  left : ∀ h ∈ A, HClosed p q h
  right : ∀ h ∈ A, VClosed p q h
  stable : ∀ h ∈ A, ∀ i, 2 ≤ i → trim D i h ∈ A

theorem remove_pairs (hs : Function.Surjective π) (hq : Quiet π)
    (ha : Prepared π D p q A) (n : ℕ) : ∃ h ∈ A, PairTest D p q n h := by
  induction n with
  | zero =>
    obtain ⟨h,hh⟩ := ha.start
    exact ⟨h,hh,fun i j hi _ hj _ ht => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨h,hh,ht⟩ := ih
    by_cases hn : 2 ≤ n+1
    · refine ⟨_,ha.stable h hh _ hn,?_⟩
      intro i j hi hip hj hjq he y hy z hz
      rw [trim_pair D hs hq (ha.act h hh) (ha.right h hh) (ha.left h hh) hy hz]
      by_cases hjn : i+j = n+1
      · rw [hjn,sub_self,zero_smul,smul_zero]
      rw [ht i j hi hip hj hjq (by omega) _ hy _ hz,smul_zero,smul_zero]
    exact ⟨h,hh,fun i j hi _ hj _ ht => False.elim (by omega)⟩

#print axioms trim_apply
#print axioms trim_equiv
#print axioms trim_face
#print axioms trim_integrate
#print axioms trim_pair
#print axioms remove_pairs

end WeightProof.Pass
