import PassMiddle

/-!
Pairing the two directions with the eigenspaces of a doubling operation.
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


open WeightProof.Polar

def Spectrum (σ : H →* H) :=
  ∀ d : ℕ, 0 < d → ∀ x, x ∈ band (fwd d σ) 1 d

structure Copies (π : G →* P) where
  up : G →* G
  down : P →* P
  fibre : π.ker →* π.ker
  square : ∀ a, π (up a) = down (π a)
  restrict : ∀ a : π.ker, up a.val = (fibre a).val
  baseLaw : Spectrum down
  fibreLaw : Spectrum fibre

def Eigen (σ : H →* H) (d i : ℕ) (x : Chain H) :=
  x ∈ Cycle H d ∧ push σ x - (2 : ℚ)^i • x ∈ Boundary H d

theorem form_test {σ : H →* H} (hs : Spectrum σ) (hd : 0 < d) (f : Form H)
    (hb : ∀ z ∈ Boundary H d, f z = 0)
    (hv : ∀ i, 1 ≤ i → i ≤ d → ∀ z, Eigen σ d i z → f z = 0)
    (x : Chain H) (hx : x ∈ Cycle H d) : f x = 0 := by
  let L : Hom H d →ₗ[ℚ] ℚ := (Reln H d).liftQ (f.comp (Cycle H d).subtype)
    (by intro y hy;exact hb y.val hy)
  have he : band (fwd d σ) 1 d ≤ LinearMap.ker L := by
    refine band_le ?_
    intro i hi hin y hy
    obtain ⟨z,rfl⟩ := cl_surj d y
    refine hv i hi hin z.val ⟨z.prop,?_⟩
    change (pushCycle d σ z - (2:ℚ)^i • z).val ∈ Boundary H d
    rw [← cl_zero,map_sub,← fwd_cl,map_smul,hy,sub_self]
  exact he (hs d hd (cl d ⟨x,hx⟩))

theorem rel_incl (K : Subgroup G) {z : Chain K} (hz : z ∈ Cycle K d) :
    RelCycle K d (push K.subtype z) := by
  refine ⟨send_degree _ (graded_le hz.1),?_⟩
  have he := normal_difference K (raw z)
  rw [← bd_eq,show bd z = 0 from hz.2,map_zero,zero_sub] at he
  rw [raw_push]
  exact (Submodule.neg_mem_iff _).mp he

theorem on_left (hs : Function.Surjective π) (hq : Quiet π) (he : EquivBox π h)
    (hv : VClosed p q h) (hh : HClosed p q h)
    {z : Chain π.ker} (hz : z ∈ Cycle π.ker q)
    (y) (hy : y ∈ Boundary P p) : h y (push π.ker.subtype z) = 0 := by
  obtain ⟨t,ht,rfl⟩ := hy
  have hc := rel_incl _ hz
  rw [bd_eq,normalize hs hq he hv (raw_degree (graded_le ht)) hc]
  exact hh t (graded_le ht) _ hc.1

theorem on_right (he : EquivBox π h) (hv : VClosed p q h)
    {y : Chain P} (hy : y ∈ Cycle P p)
    (z) (hz : z ∈ Boundary π.ker q) : h y (push π.ker.subtype z) = 0 := by
  obtain ⟨t,ht,rfl⟩ := hz
  have hc := fixed_rel (fix he y) (normal_difference π.ker (raw t))
  rw [map_sub,sub_eq_zero,← bd_eq,← raw_push] at hc
  rw [hc]
  exact hv _ (graded_le hy.1) _ (send_degree _ (graded_le ht))

def PairTest (D : Copies π) (p q n : ℕ) (h : Box G P) :=
  ∀ i j, 1 ≤ i → i ≤ p → 1 ≤ j → j ≤ q → i+j ≤ n →
    ∀ y, Eigen D.down p i y → ∀ z, Eigen D.fibre q j z → h y (push π.ker.subtype z) = 0

theorem pair_test {D : Copies π} (hs : Function.Surjective π) (hq : Quiet π)
    (he : EquivBox π h) (hv : VClosed p q h) (hh : HClosed p q h)
    (hl : 0 < p) (hr : 0 < q) (ht : PairTest D p q (p+q) h) : MixedZero π p q h := by
  intro y hy z hz
  refine form_test D.baseLaw hl (h.flip (push π.ker.subtype z)) (on_left hs hq he hv hh hz)
    (fun i hi hip t hu => ?_) y hy
  exact form_test D.fibreLaw hr ((h t).comp (push π.ker.subtype)) (on_right he hv hu.1)
    (fun j hj hjq => ht i j hi hip hj hjq (by omega) t hu) z hz

#print axioms form_test
#print axioms rel_incl
#print axioms on_left
#print axioms on_right
#print axioms pair_test

end WeightProof.Pass
